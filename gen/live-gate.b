@moduledoc """
The live-config gate (the live-config design, plan row 6): config read outside the live reducer model may fall, never grow, so new code is born inside the model and the old debt only shrinks. `settei::gate` measures; hadome judges. The seven parts:

1. subject key: `<rule>::<repo>/<file>`, one row per rule per file (`settei::gate` names the rules, the skips and the waiver).
2. measure: the count of the file's lines the rule matches.
3. direction: only-down.
4. record: `--baseline PATH`, by default `live-config.baseline` in the working directory, kept where the fleet's repository names may be read, rows `live-config: <key> <count>`, written by hadome's record with every `# receipt:` line kept.
5. verdict: a new key, a grown count, a blind place (an absent or unreadable root or tree), a key no longer measured and an unbanked shrink are each red.
6. bank and raise: `--record` banks every fall and drops every gone key; a new key or a raise needs `--record --receipt "<kind>: <why>"` with a kind of hadome's receipt_kinds.
7. gate: this file's tests run as the Bluefile check `live-gate` (stage ci) in the bidama CI flow; the fleet run is `blue run gen/live-gate.b -- --fleet ~/code/github/pleme-io`.

Modes: `--fleet ROOT` judges every repository directly under ROOT against every row; `--repo PATH` judges one repository against its own rows only, so a repository with no rows has every finding red. The repository is named by its checkout: the directory's name, or for a worktree the repository it was added from; `--as NAME` names it outright. `--baseline PATH` names another ledger.

`--prepush` is the push's judgement, the repo-forge `.githooks/pre-push` row: a new key, a grown count and a blind place stay red, and a fall prints its bank command and passes, because the ledger is banked in its own repository, not in the one being pushed. `PLEME_LIVE_GATE_OFF=1` judges nothing and says so.

    usage_text == "usage: blue run gen/live-gate.b -- (--fleet ROOT | --repo PATH [--as NAME]) [--baseline PATH] [--prepush] [--record [--receipt \"<kind>: <why>\"]]" #=> true
"""

use("hadome", %i[blind failures orphans parse record recorded row shrunk])
use("kyohi", %i[ok? refusal_of value])
use("moji", %i[after_first before_first includes])
use("retsu", %i[is_empty size])
use("settei/gate")
use("shisutemu", [:read_or])

@doc """
KIND: The name of the rows this gate records.
"""
KIND = "live-config"

@doc """
usage_text: how the gate is run.
"""
def usage_text()
  "usage: blue run gen/live-gate.b -- (--fleet ROOT | --repo PATH [--as NAME]) [--baseline PATH] [--prepush] [--record [--receipt \"<kind>: <why>\"]]"
end

@doc """
repo_name_of: the repository a checkout at `path` belongs to, given its `.git` file's text (nil when `.git` is a directory): a worktree's file names `<repo>/.git/worktrees/<name>`, and the repository is `<repo>`; otherwise the directory's own name.

    repo_name_of("/w/fix-1", "gitdir: /src/ukai/.git/worktrees/fix-1\n") #=> "ukai"
    repo_name_of("/src/ukai", nil) #=> "ukai"
    repo_name_of("/src/sub", "gitdir: ../.git/modules/sub\n") #=> "sub"
"""
def repo_name_of(path, gitfile)
  if gitfile != nil and includes(gitfile, "/.git/worktrees/")
    path_basename(
      before_first(trim(after_first(gitfile, "gitdir:")), "/.git/worktrees/")
    )
  else
    path_basename(path)
  end
end

@doc """
repo_name: the repository a checkout belongs to, read from its `.git`.
"""
def repo_name(path)
  dot = path_join(path, ".git")
  repo_name_of(
    path,
    if is_file?(dot)
      read_file(dot)
    end
  )
end

@doc """
renamed: a path under one repository name moved under another.

    renamed("wt/src/x.rs", "wt", "ukai") #=> "ukai/src/x.rs"
    renamed("wt", "wt", "ukai") #=> "ukai"
    renamed("wtx/a.rs", "wt", "ukai") #=> "wtx/a.rs"
"""
def renamed(path, from, to)
  if path == from
    to
  elsif starts_with?(path, "#{from}/")
    "#{to}/#{after_first(path, "/")}"
  else
    path
  end
end

@doc """
rekeyed: a measure taken under one repository name, keyed under another: a worktree's directory name to its repository's.

    rekeyed([{key: "rust-env::wt/x.rs", size: 1}, {key: "walk::wt", blind: "b"}, {waiver: "wt/y.rs", reason: "r"}], "wt", "ukai") == [{key: "rust-env::ukai/x.rs", size: 1}, {key: "walk::ukai", blind: "b"}, {waiver: "ukai/y.rs", reason: "r"}] #=> true
"""
def rekeyed(measured, from, to)
  map(
    fn(m)
      if m[:waiver] != nil
        assoc(m, :waiver, renamed(m[:waiver], from, to))
      else
        assoc(
          m,
          :key,
          "#{before_first(m[:key], "::")}::#{renamed(after_first(m[:key], "::"), from, to)}"
        )
      end
    end,
    measured
  )
end

@doc """
measure_repo: every finding, blind place and waiver of the checkout at `path`, keyed under the repository `name`; a model repository yields none.
"""
def measure_repo(path, name)
  if member?(name, settei::gate::model_repos)
    []
  elsif is_dir?(path)
    rekeyed(
      settei::gate::repo(path_dirname(path), path_basename(path)),
      path_basename(path),
      name
    )
  else
    [settei::gate::blind("root::#{path}", "absent or not a directory")]
  end
end

@doc """
option: the word after a flag in argv, or nil when the flag is absent.

    option(["--fleet", "/r", "--record"], "--fleet") #=> "/r"
    option(["--record"], "--fleet") #=> nil
"""
def option(args, flag)
  at = position(flag, args)
  if at < 0
    nil
  else
    args[at + 1]
  end
end

@doc """
default_baseline: the ledger at this repository's root: GEN_ROOT under the check, the working directory otherwise.
"""
def default_baseline()
  path_join(getenv("GEN_ROOT", "."), "live-config.baseline")
end

@doc """
bank_command: the command that banks this run's falls.

    bank_command(["--fleet", "/r"]) #=> "blue run gen/live-gate.b -- --fleet /r --record"
    bank_command(["--repo", "/r/a", "--baseline", "/b"]) #=> "blue run gen/live-gate.b -- --repo /r/a --baseline /b --record"
"""
def bank_command(args)
  kept = filter((f) -> option(args, f) != nil, %w[--fleet --repo --baseline])
  "blue run gen/live-gate.b -- #{join(map((f) -> "#{f} #{option(args, f)}", kept), " ")} --record"
end

@doc """
scoped: the rows of the gate's kind, and of one repository when `scope` names it.

    scoped([row("live-config", "rust-env::a/x.rs", 1), row("live-config", "rust-env::b/x.rs", 1), row("other", "k", 1)], "a") #=> [row("live-config", "rust-env::a/x.rs", 1)]
"""
def scoped(rows, scope)
  filter(
    fn(r)
      r[:kind] == KIND and
        (scope.nil? or settei::gate::repo_of(r[:key]) == scope)
    end,
    rows
  )
end

@doc """
judged: the measures hadome judges: every counted finding and every blind place.

    judged([{key: "a", size: 1}, {key: "b", blind: "x"}, {waiver: "r/f", reason: "y"}]) #=> [{key: "a", size: 1}, {key: "b", blind: "x"}]
"""
def judged(measured)
  append(settei::gate::findings(measured), settei::gate::blinds(measured))
end

@doc """
reds: the debt a measure adds to its rows: a new key, a grown count or a blind place (hadome's failures). `scope` limits the rows to one repository, or nil for all.

    size(reds([row("live-config", "rust-env::a/x.rs", 2)], [{key: "rust-env::a/x.rs", size: 3}], nil)) #=> 1
    reds([row("live-config", "rust-env::a/x.rs", 2)], [{key: "rust-env::a/x.rs", size: 1}], nil) #=> []
"""
def reds(rows, measured, scope)
  map(second, failures(scoped(rows, scope), KIND, judged(measured)))
end

@doc """
falls: the debt a measure no longer carries and the rows still record: a key no longer measured (orphans) or a count below its row (shrunk), each with the command that banks it.

    falls([row("live-config", "rust-env::a/x.rs", 2)], [{key: "rust-env::a/x.rs", size: 1}], nil, "B") == ["live-config: rust-env::a/x.rs measures 1, below its recorded 2; bank the gain: B"] #=> true
"""
def falls(rows, measured, scope, bank)
  mine = scoped(rows, scope)
  counted = settei::gate::findings(measured)
  append(
    map(
      fn(k)
        "#{KIND}: #{k} is recorded at #{to_s(recorded(mine, KIND, k))} and no longer measured; bank it: #{bank}"
      end,
      orphans(mine, KIND, map((m) -> m[:key], counted))
    ),
    map(
      fn(m)
        "#{KIND}: #{m[:key]} measures #{to_s(m[:size])}, below its recorded #{to_s(recorded(mine, KIND, m[:key]))}; bank the gain: #{bank}"
      end,
      shrunk(mine, KIND, counted)
    )
  )
end

@doc """
problems: why a measure fails its rows: its reds, then its falls, since a fall not yet banked lets a later rise hide under the old row.

    problems([row("live-config", "rust-env::a/x.rs", 2)], [{key: "rust-env::a/x.rs", size: 2}], nil, "bank") #=> []
"""
def problems(rows, measured, scope, bank)
  append(reds(rows, measured, scope), falls(rows, measured, scope, bank))
end

@doc """
verdict: the lines a judged run prints and its exit status: with `prepush`, only the reds stop it and the falls are printed as notices; otherwise every problem stops it.

    verdict(["r"], ["f"], true)[:status] #=> 1
    verdict([], ["f"], true) == {status: 0, out: ["f"], err: []} #=> true
    verdict([], ["f"], false) == {status: 1, out: [], err: ["f"]} #=> true
    verdict([], [], false) == {status: 0, out: [], err: []} #=> true
"""
def verdict(red, fell, prepush)
  stops = if prepush
    red
  else
    append(red, fell)
  end
  if is_empty(stops)
    {
      status: 0,
      out: if prepush
        fell
      else
        []
      end,
      err: []
    }
  else
    {status: 1, out: [], err: stops}
  end
end

@doc """
absent_text: what a run with no ledger at `path` says: a push names where the private ledger is found and the one-push way past it; any other run names the first record.

    includes(absent_text(["--repo", "/r/a", "--prepush"], "/b"), "PLEME_LIVE_CONFIG_BASELINE") #=> true
    includes(absent_text(["--fleet", "/r"], "/b"), "first-measure") #=> true
"""
def absent_text(args, path)
  if member?("--prepush", args)
    "#{KIND}: no baseline at #{path}. The ledger names every repository, so it is kept outside public repositories: point PLEME_LIVE_CONFIG_BASELINE at it, or push once with PLEME_LIVE_GATE_OFF=1"
  else
    "#{KIND}: no baseline at #{path}; record one: #{bank_command(args)} --receipt \"first-measure: <why>\""
  end
end

@doc """
switched_off: the run's answer when PLEME_LIVE_GATE_OFF turns the gate off: nil when it is unset, 0 when it is 1, 64 for any other value.

    switched_off("") #=> nil
    switched_off("1") #=> 0
    switched_off("yes") #=> 64
"""
def switched_off(v)
  if v == ""
    nil
  elsif v == "1"
    0
  else
    64
  end
end

@doc """
ledger: the rows a record writes: the rows outside `scope` as they stand, then this measure's findings and blind places.

    ledger([row("live-config", "rust-env::b/x.rs", 1)], [{key: "rust-env::a/y.rs", size: 2}], "a") #=> [row("live-config", "rust-env::b/x.rs", 1), row("live-config", "rust-env::a/y.rs", 2)]
"""
def ledger(rows, measured, scope)
  kept = if scope.nil?
    []
  else
    filter((r) -> not member?(r, scoped(rows, scope)), scoped(rows, nil))
  end
  append(
    kept,
    map(
      fn(m)
        if m[:blind] != nil
          blind(KIND, m[:key], m[:blind])
        else
          row(KIND, m[:key], m[:size])
        end
      end,
      judged(measured)
    )
  )
end

@doc """
report: the lines every run prints: the total per rule, then each waiver with its reason.

    report([{key: "rust-env::a/x.rs", size: 2}, {waiver: "a/y.rs", reason: "boot"}]) == ["rust-env 2", "rust-parse 0", "rust-restart-store 0", "rust-fanout 0", "blue-getenv 0", "waiver: a/y.rs: boot"] #=> true
"""
def report(measured)
  append(
    map((t) -> "#{t[:rule]} #{to_s(t[:size])}", settei::gate::totals(measured)),
    map(
      (w) -> "waiver: #{w[:waiver]}: #{w[:reason]}",
      settei::gate::waivers(measured)
    )
  )
end

@doc """
run: the gate over parsed arguments, answering the exit status: 0 held or recorded, 1 red or refused, 64 a usage error.
"""
def run(args)
  off = switched_off(getenv("PLEME_LIVE_GATE_OFF", ""))
  if off == 0
    write_stderr(
      unlines(["#{KIND}: off (PLEME_LIVE_GATE_OFF=1); nothing judged"])
    )
    0
  elsif off != nil
    write_stderr(
      unlines(
        [
          "#{KIND}: PLEME_LIVE_GATE_OFF is \"#{getenv("PLEME_LIVE_GATE_OFF")}\"; the one value it takes is 1"
        ]
      )
    )
    64
  else
    judge(args)
  end
end

@doc """
judge: the gate over parsed arguments once it is on.
"""
def judge(args)
  fleet_root = option(args, "--fleet")
  repo_path = option(args, "--repo")
  path = option(args, "--baseline") or default_baseline
  if fleet_root.nil? and repo_path.nil? or
      fleet_root != nil and repo_path != nil
    write_stderr(unlines([usage_text]))
    64
  else
    scope = if fleet_root.nil?
      option(args, "--as") or repo_name(repo_path)
    end
    measured = if fleet_root.nil?
      measure_repo(repo_path, scope)
    else
      settei::gate::fleet(fleet_root)
    end
    write_stdout(unlines(report(measured)))
    if member?("--record", args)
      written = record(
        path,
        ledger(parse(read_or(path, "")), measured, scope),
        {receipt: option(args, "--receipt")}
      )
      if ok?(written)
        write_stdout(
          unlines(["recorded #{to_s(value(written))} row(s) to #{path}"])
        )
        0
      else
        write_stderr(unlines([second(refusal_of(written))]))
        1
      end
    elsif not is_file?(path)
      write_stderr(unlines([absent_text(args, path)]))
      1
    else
      rows = parse(read_file(path))
      v = verdict(
        reds(rows, measured, scope),
        falls(rows, measured, scope, bank_command(args)),
        member?("--prepush", args)
      )
      if v[:status] == 0
        write_stdout(
          unlines(
            append(
              v[:out],
              [
                "held: #{to_s(size(settei::gate::findings(measured)))} finding(s) against #{path}"
              ]
            )
          )
        )
      else
        write_stderr(unlines(v[:err]))
      end
      v[:status]
    end
  end
end

@doc """
main: Runs the gate, and exits with its verdict.
"""
def main()
  exit_with(run(argv))
end

@doc """
fixture: Writes files into a directory for a test.
"""
def fixture(dir, files)
  map(
    fn(f)
      at = path_join(dir, f[0])
      mkdir_p(path_dirname(at))
      write_file(at, f[1])
    end,
    files
  )
  dir
end

test "a new key, a grown count, a blind place, a gone key and an unbanked shrink are each red; a held count is green"
  rows = [
    row(KIND, "rust-env::a/x.rs", 2),
    row(KIND, "rust-env::a/gone.rs", 1),
    row(KIND, "blue-getenv::a/y.b", 3)
  ]
  held = [
    {key: "rust-env::a/x.rs", size: 2},
    {key: "blue-getenv::a/y.b", size: 3}
  ]
  assert problems(
    [row(KIND, "rust-env::a/x.rs", 2)],
    [{key: "rust-env::a/x.rs", size: 2}],
    nil,
    "B"
  ) == []
  assert size(problems(rows, held, nil, "B")) == 1
  assert size(
    problems(
      rows,
      append(held, [{key: "rust-env::a/new.rs", size: 1}]),
      nil,
      "B"
    )
  ) == 2
  grown = [
    {key: "rust-env::a/x.rs", size: 3},
    {key: "blue-getenv::a/y.b", size: 3},
    {key: "rust-env::a/gone.rs", size: 1}
  ]
  assert size(problems(rows, grown, nil, "B")) == 1
  fell = [
    {key: "rust-env::a/x.rs", size: 1},
    {key: "blue-getenv::a/y.b", size: 3},
    {key: "rust-env::a/gone.rs", size: 1}
  ]
  assert size(problems(rows, fell, nil, "B")) == 1
  blinded = append(fell, [{key: "walk::a", blind: "unreadable"}])
  assert size(problems(rows, blinded, nil, "B")) == 2
end

test "a repository is judged against its own rows: no rows makes every finding red, and another repository's rows are no orphans"
  rows = [row(KIND, "rust-env::b/x.rs", 1)]
  assert size(
    problems(
      rows,
      [
        {key: "rust-env::a/x.rs", size: 1},
        {key: "blue-getenv::a/y.b", size: 1}
      ],
      "a",
      "B"
    )
  ) == 2
  assert problems(rows, [], "a", "B") == []
  assert problems(rows, [{key: "rust-env::b/x.rs", size: 1}], "b", "B") == []
end

test "the gate end to end: an absent root is red, a first record needs a receipt, one more finding is red, a banked shrink holds"
  dir = temp_dir("live-gate")
  base = path_join(dir, "live-config.baseline")
  root = fixture(
    path_join(dir, "fleet"),
    [
      [
        "ukai/src/main.rs",
        join_lines(["env::var(\"UKAI_A\")", "env::var(\"UKAI_B\")"])
      ],
      ["arnes/app.b", "getenv(\"A\", nil)"]
    ]
  )
  assert run(["--fleet", path_join(dir, "absent"), "--baseline", base]) == 1
  assert run(["--fleet", root, "--baseline", base]) == 1
  assert run(["--fleet", root, "--baseline", base, "--record"]) == 1
  assert run(
    [
      "--fleet",
      root,
      "--baseline",
      base,
      "--record",
      "--receipt",
      "first-measure: the fixture"
    ]
  ) == 0
  assert run(["--fleet", root, "--baseline", base]) == 0
  fixture(
    root,
    [
      [
        "ukai/src/main.rs",
        join_lines(
          [
            "env::var(\"UKAI_A\")",
            "env::var(\"UKAI_B\")",
            "env::var(\"UKAI_C\")"
          ]
        )
      ]
    ]
  )
  assert run(["--fleet", root, "--baseline", base]) == 1
  assert run(["--fleet", root, "--baseline", base, "--record"]) == 1
  fixture(root, [["ukai/src/main.rs", "env::var(\"UKAI_A\")"]])
  assert run(["--fleet", root, "--baseline", base]) == 1
  assert run(["--fleet", root, "--baseline", base, "--record"]) == 0
  assert run(["--fleet", root, "--baseline", base]) == 0
  assert run(["--repo", path_join(root, "ukai"), "--baseline", base]) == 0
  fixture(root, [["fresh/src/main.rs", "env::var(\"FRESH_A\")"]])
  assert run(["--repo", path_join(root, "fresh"), "--baseline", base]) == 1
  assert run(["--fleet", root, "--baseline", base]) == 1
end

test "a push: a fall passes with its bank command, a grown count and an absent ledger are red, a worktree is judged as its repository"
  dir = temp_dir("live-gate-push")
  base = path_join(dir, "live-config.baseline")
  root = fixture(
    path_join(dir, "fleet"),
    [
      [
        "ukai/src/main.rs",
        join_lines(["env::var(\"UKAI_A\")", "env::var(\"UKAI_B\")"])
      ]
    ]
  )
  ukai = path_join(root, "ukai")
  assert run(
    [
      "--fleet",
      root,
      "--baseline",
      base,
      "--record",
      "--receipt",
      "first-measure: the fixture"
    ]
  ) == 0
  assert run(["--repo", ukai, "--baseline", base, "--prepush"]) == 0
  fixture(root, [["ukai/src/main.rs", "env::var(\"UKAI_A\")"]])
  assert run(["--repo", ukai, "--baseline", base, "--prepush"]) == 0
  assert run(["--repo", ukai, "--baseline", base]) == 1
  fixture(
    root,
    [
      [
        "ukai/src/main.rs",
        join_lines(
          [
            "env::var(\"UKAI_A\")",
            "env::var(\"UKAI_B\")",
            "env::var(\"UKAI_C\")"
          ]
        )
      ]
    ]
  )
  assert run(["--repo", ukai, "--baseline", base, "--prepush"]) == 1
  wt = fixture(
    path_join(dir, "worktrees/fix"),
    [
      ["src/main.rs", "env::var(\"UKAI_A\")"],
      [".git", unlines(["gitdir: #{ukai}/.git/worktrees/fix"])]
    ]
  )
  assert run(["--repo", wt, "--baseline", base, "--prepush"]) == 0
  assert run(["--repo", wt, "--as", "fix", "--baseline", base, "--prepush"]) ==
    1
  assert run(
    ["--repo", ukai, "--baseline", path_join(dir, "absent"), "--prepush"]
  ) == 1
end
