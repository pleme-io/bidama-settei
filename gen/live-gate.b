@moduledoc """
The live-config gate (the live-config design, plan row 6): config read outside the live reducer model may fall, never grow, so new code is born inside the model and the old debt only shrinks. `settei::gate` measures; hadome judges. The seven parts:

1. subject key: `<rule>::<repo>/<file>`, one row per rule per file (`settei::gate` names the rules, the skips and the waiver).
2. measure: the count of the file's lines the rule matches.
3. direction: only-down.
4. record: `--baseline PATH`, by default `live-config.baseline` in the working directory, kept where the fleet's repository names may be read, rows `live-config: <key> <count>`, written by hadome's record with every `# receipt:` line kept.
5. verdict: a new key, a grown count, a blind place (an absent or unreadable root or tree), a key no longer measured and an unbanked shrink are each red.
6. bank and raise: `--record` banks every fall and drops every gone key; a new key or a raise needs `--record --receipt "<kind>: <why>"` with a kind of hadome's receipt_kinds.
7. gate: this file's tests run as the Bluefile check `live-gate` (stage ci) in the bidama CI flow; the fleet run is `blue run gen/live-gate.b -- --fleet ~/code/github/pleme-io`.

Modes: `--fleet ROOT` judges every repository directly under ROOT against every row; `--repo PATH` judges one repository against its own rows only, so a repository with no rows has every finding red. `--baseline PATH` names another ledger.

    usage_text == "usage: blue run gen/live-gate.b -- (--fleet ROOT | --repo PATH) [--baseline PATH] [--record [--receipt \"<kind>: <why>\"]]" #=> true
"""

use("hadome", %i[blind failures orphans parse record recorded row shrunk])
use("kyohi", %i[ok? refusal_of value why])
use("retsu", %i[is_empty size])
use("settei/gate")
use("shisutemu", [:read_or])

KIND = "live-config"

@doc """
usage_text: how the gate is run.
"""
def usage_text()
  "usage: blue run gen/live-gate.b -- (--fleet ROOT | --repo PATH) [--baseline PATH] [--record [--receipt \"<kind>: <why>\"]]"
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
problems: why a measure fails its rows: new, grown or blind (hadome's failures), recorded and no longer measured (orphans), or fallen and not yet banked (shrunk). `scope` limits the rows to one repository, or nil for all.

    problems([row("live-config", "rust-env::a/x.rs", 2)], [{key: "rust-env::a/x.rs", size: 2}], nil, "bank") #=> []
"""
def problems(rows, measured, scope, bank)
  mine = scoped(rows, scope)
  counted = settei::gate::findings(measured)
  append(
    map(why, failures(mine, KIND, judged(measured))),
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
  )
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
  fleet_root = option(args, "--fleet")
  repo_path = option(args, "--repo")
  path = option(args, "--baseline") or default_baseline
  if fleet_root.nil? and repo_path.nil? or
      fleet_root != nil and repo_path != nil
    write_stderr(unlines([usage_text]))
    64
  else
    scope = if fleet_root.nil?
      path_basename(repo_path)
    end
    measured = if fleet_root.nil?
      if is_dir?(repo_path)
        settei::gate::repo(path_dirname(repo_path), scope)
      else
        [settei::gate::blind("root::#{repo_path}", "absent or not a directory")]
      end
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
        write_stderr(unlines([why(refusal_of(written))]))
        1
      end
    elsif not is_file?(path)
      write_stderr(
        unlines(
          [
            "#{KIND}: no baseline at #{path}; record one: #{bank_command(args)} --receipt \"first-measure: <why>\""
          ]
        )
      )
      1
    else
      bad = problems(
        parse(read_file(path)),
        measured,
        scope,
        bank_command(args)
      )
      if is_empty(bad)
        write_stdout(
          unlines(
            [
              "held: #{to_s(size(settei::gate::findings(measured)))} finding(s) against #{path}"
            ]
          )
        )
        0
      else
        write_stderr(unlines(bad))
        1
      end
    end
  end
end

def main()
  exit_with(run(argv))
end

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
