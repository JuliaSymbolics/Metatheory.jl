using Pkg, Random, SHA, TOML

const MT_UUID = "e9d8d322-4543-424a-9be4-0cc815abe26c"
const THEORIES = ("basic_maths", "propositional_logic", "calculational_logic", "while_superinterpreter")

function empty_output(path)
  out = abspath(path)
  mkpath(out)
  isempty(readdir(out)) || error("refusing nonempty benchmark output: $out")
  realpath(out)
end

function revision(tree)
  project = TOML.parsefile(joinpath(tree, "Project.toml"))
  project["name"] == "Metatheory" && project["uuid"] == MT_UUID && isfile(joinpath(tree, "src", "Metatheory.jl")) ||
    error("not a Metatheory checkout")
  realpath(readchomp(`git -C $tree rev-parse --show-toplevel`)) == tree || error("not a repository root")
  readchomp(`git -C $tree rev-parse HEAD`)
end

function identities(manifest)
  sort!([(name, pkg["uuid"], get(pkg, "version", ""), get(pkg, "git-tree-sha1", ""))
         for (name, packages) in manifest["deps"] for pkg in packages if pkg["uuid"] != MT_UUID])
end
function verify_dependencies(original, current)
  identities(original) == identities(current) || error("incompatible dependency identities")
end

function environment(suite, tree, env)
  project = TOML.parsefile(joinpath(suite, "Project.toml"))
  manifest = TOML.parsefile(joinpath(suite, "Manifest.toml"))
  package = only(manifest["deps"]["Metatheory"])
  package["uuid"] == MT_UUID && package["path"] == project["sources"]["Metatheory"]["path"] == ".." ||
    error("incompatible Metatheory source")
  package["path"] = project["sources"]["Metatheory"]["path"] = tree
  mkpath(env)
  for (name, data) in (("Project", project), ("Manifest", manifest))
    open(io -> TOML.print(io, data), joinpath(env, "$name.toml"), "w")
  end
  Pkg.activate(env)
  Pkg.develop(path = tree, preserve = Pkg.PRESERVE_ALL)
  Pkg.instantiate(; allow_autoprecomp = false)
  resolved = TOML.parsefile(joinpath(env, "Manifest.toml"))
  verify_dependencies(manifest, resolved)
  realpath(only(resolved["deps"]["Metatheory"])["path"]) == tree || error("Metatheory source changed")
  env
end

function suite_files(tree)
  files = [joinpath("examples", name * "_theory.jl") for name in THEORIES]
  for (root, dirs, names) in walkdir(joinpath(tree, "benchmark"))
    filter!(!=("target"), dirs)
    append!(files, (relpath(joinpath(root, n), tree) for n in names))
  end
  [(f, open(sha256, joinpath(tree, f))) for f in sort!(files)]
end

function select_suite(base, head)
  legacy = joinpath(base, "benchmark")
  bootstrap = !isfile(joinpath(legacy, "run.jl"))
  bootstrap && any(f -> ispath(joinpath(legacy, f)), ("worker.jl", "Manifest.toml", "rust")) &&
    error("incomplete base harness")
  suite = bootstrap ? joinpath(head, "benchmark") : legacy
  for path in ("run.jl", "worker.jl", "Project.toml", "Manifest.toml", "rust/Cargo.lock")
    isfile(joinpath(suite, path)) || error("incompatible harness: missing $path")
  end
  (; suite, bootstrap)
end

function resident_bytes(pid)
  Sys.islinux() || return 0
  path = "/proc/$pid/status"
  status = try
    read(path, String)
  catch e
    isfile(path) && rethrow()
    return 0
  end
  m = match(r"(?m)^VmRSS:\s+(\d+) kB", status)
  isnothing(m) ? 0 : parse(Int, m[1]) * 1024
end

function run_limited(cmd, seconds; max_rss = 10 * 1024^3)
  child = run(pipeline(Cmd(cmd; detach = true), stdout = stdout, stderr = stderr); wait = false)
  pid = getpid(child)
  state = timedwait(() -> process_exited(child) || resident_bytes(pid) > max_rss, seconds; pollint = 0.25)
  if state == :timed_out || !process_exited(child)
    # The detached worker owns its process group, including a possible Cargo build.
    if Sys.isunix()
      ccall(:kill, Cint, (Cint, Cint), -pid, Base.SIGKILL)
    end
    process_exited(child) || kill(child, Base.SIGKILL)
    wait(child)
    return "resource_limit"
  end
  success(child) ? "ok" : "error"
end

function worker(mode, suite, tree, role, out, env)
  script = joinpath(suite, "worker.jl")
  cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no --project=$env $script $mode $suite $tree $role $out`
  run_limited(cmd, mode == "rust" ? 1200 : 600)
end

function run_section(meta, name, trees, suite_tree, env, tmp, out, bootstrap)
  suite = joinpath(suite_tree, "benchmark")
  dir = mkpath(joinpath(out, name))
  suite_sha = revision(suite_tree)
  order = name == "candidate" ? ["head"] : isodd(meta.attempt) ? ["base", "head"] : ["head", "base"]
  section = (; name, suite_sha, bootstrap, order, failures = Dict{String,String}())
  write(joinpath(dir, "meta.json"), JSON.json((; meta..., name, suite_sha)))
  status = worker("freeze", suite, suite_tree, "freeze", dir, env)
  status == "ok" || return (; section..., rows = [], errors = [status])
  frozen = JSON.parsefile(joinpath(dir, "frozen.json"))
  keys = expected_keys(frozen, name, meta, suite_sha)
  for role in [order; "rust"]
    tree = role == "rust" ? suite_tree : trees[role]
    status = try
      if role == "rust"
        cargo = joinpath(suite, "rust", "Cargo.toml")
        run(`cargo fetch --locked --manifest-path $cargo`)
        worker("rust", suite, tree, role, dir, env)
      else
        private = tree == suite_tree ? env : environment(suite, tree, joinpath(tmp, name, role))
        worker("mt", suite, tree, role, dir, private)
      end
    catch e
      @error "incompatible worker" name role exception = (e, catch_backtrace())
      "incompatible"
    end
    status == "ok" || (section.failures[role] = status)
  end
  evidence = collect_rows(dir, keys, section.failures)
  (; section..., frozen.digest, frozen.sources, frozen_sha = file_sha(joinpath(dir, "frozen.json")), evidence...)
end

function coordinate(meta, trees, selection, env, tmp, out)
  suite_tree = dirname(selection.suite)
  sections = Any[run_section(meta, "comparison", trees, suite_tree, env, tmp, out, selection.bootstrap)]
  if !selection.bootstrap
    head = trees["head"]
    try
      if suite_files(trees["base"]) != suite_files(head)
        candidate = environment(joinpath(head, "benchmark"), head, joinpath(tmp, "candidate"))
        push!(sections, run_section(meta, "candidate", trees, head, candidate, tmp, out, false))
      end
    catch e
      @error "candidate incompatible" exception = (e, catch_backtrace())
      push!(sections, (; name = "candidate", suite_sha = meta.head, bootstrap = false, rows = [], errors = ["incompatible"]))
    end
  end
  report = (; meta..., sections)
  write(joinpath(out, "results.json"), JSON.json(report))
  open(io -> render_report(io, report), joinpath(out, "body.md"), "w")
  all(s -> !isempty(s.rows) && isempty(s.failures) && isempty(s.errors) && all(valid, s.rows), sections)
end

function run_link()
  id = get(ENV, "GITHUB_RUN_ID", "")
  isempty(id) && return "Local run"
  "[Run]($(ENV["GITHUB_SERVER_URL"])/$(ENV["GITHUB_REPOSITORY"])/actions/runs/$id)"
end

function main(base, head, output)
  out = empty_output(output)
  link = run_link()
  base_sha = head_sha = "unknown"
  try
    trees = Dict("base" => realpath(base), "head" => realpath(head))
    base_sha = revision(trees["base"])
    head_sha = revision(trees["head"])
    selection = select_suite(trees["base"], trees["head"])
    meta = (; base = base_sha, head = head_sha, link, run_id = randstring(24),
            attempt = parse(Int, get(ENV, "GITHUB_RUN_ATTEMPT", "1")),
            runner = get(ENV, "RUNNER_NAME", gethostname()), cpu = Sys.CPU_NAME,
            platform = Sys.MACHINE, julia = string(VERSION), threads = Threads.nthreads(),
            rustc = isnothing(Sys.which("rustc")) ? nothing : readchomp(`rustc -V`),
            cargo = isnothing(Sys.which("cargo")) ? nothing : readchomp(`cargo -V`),
            environment = Dict(k => get(ENV, k, "") for k in ("JULIA_NUM_THREADS", "OPENBLAS_NUM_THREADS", "RAYON_NUM_THREADS", "CARGO_BUILD_JOBS")))
    mktempdir() do tmp
      env = environment(selection.suite, dirname(selection.suite), joinpath(tmp, "suite"))
      include(joinpath(selection.suite, "report.jl"))
      Base.invokelatest(coordinate, meta, trees, selection, env, tmp, out)
    end
  catch e
    @error "benchmark initialization failed" exception = (e, catch_backtrace())
    write(joinpath(out, "body.md"), "### Benchmark Results\n\nBase `$(first(base_sha, 8))` · Head `$(first(head_sha, 8))` · $link\n\nBenchmark initialization failed. See run logs.\n")
    false
  end
end

if abspath(PROGRAM_FILE) == @__FILE__
  length(ARGS) == 3 || error("usage: run.jl BASE_TREE HEAD_TREE OUTPUT_DIR")
  main(ARGS...) || exit(1)
end
