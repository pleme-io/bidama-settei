@moduledoc """
settei::gate (関) — the measure of the live-config gate (the live-config design, plan row 6): every line that reads configuration outside the live reducer model, counted per rule and file across a fleet of repositories, so that `gen/live-gate.b` can judge the counts with hadome against `live-config.baseline`.

A finding is keyed `<rule>::<repo>/<file>` and measures the lines of that file the rule matches. The rules are text probes, stable and simple, since a ratchet tolerates noise: `rust-env` (`env::var(` or `env::var_os(`, except a line naming HOME, PATH, USER, TMPDIR, XDG_, CARGO_ or RUST_LOG), `rust-parse` (`serde_yaml::from_`, `serde_norway::from_`, `toml::from_str` or `figment::Figment` in a file whose path holds `config`), `rust-restart-store` (`ConfigStore::load(`, `>::load(&` beside `ConfigStore`, or `::load_and_watch(`: shikumi's API before the model), `rust-fanout` (`Vec<mpsc::Sender<Arc<` in a file whose path holds `config`) and `blue-getenv` (`getenv(` in a `.b` file). The walk skips `tests` directories and `*_test*` files, vendor, target, node_modules, `result*` and every hidden directory (`.git`, `.direnv`), and the model's own repositories. A file holding `live-config-waiver:` and a reason is left out and listed as a waiver. A root or directory that cannot be read, or a tree deeper than `depth_limit` (a symlink loop), is blind: a finding with a reason and no size, which the judge counts red.

    rule_counts("src/main.rs", "let a = std::env::var(port_name);") #=> [{rule: "rust-env", size: 1}]
"""

use("moji", %i[after_first before_first includes lines trim])
use("retsu", %i[first flat_map is_empty size])

@doc """
WAIVER is the marker a source file writes, followed by a reason, to leave itself out of the gate.

    waiver("// #{WAIVER} reads the boot token") #=> "reads the boot token"
"""
WAIVER = "live-config-waiver:"

@doc """
model_repos: the repositories that implement the live model itself, which the gate never measures.

    model_repos #=> %w[shikumi pleme-hotswap-derive bidama-settei bidama-kousei]
"""
def model_repos()
  %w[shikumi pleme-hotswap-derive bidama-settei bidama-kousei]
end

@doc """
env_exempt: the names whose read is the host's, not a setting: a `rust-env` line naming one is not a finding.

    env_exempt #=> %w[HOME PATH USER TMPDIR XDG_ CARGO_ RUST_LOG]
"""
def env_exempt()
  %w[HOME PATH USER TMPDIR XDG_ CARGO_ RUST_LOG]
end

test "every exempt host name keeps an env read out of the gate, and a setting name does not"
  assert map((n) -> rust_env("env::var(\"#{n}\")"), env_exempt) ==
    map((_n) -> false, env_exempt)
  assert rust_env("env::var(\"UKAI_PORT\")")
end

@doc """
depth_limit: how deep a repository's tree may go before its walk is blind, the bound on a symlink loop.

    depth_limit #=> 40
"""
def depth_limit()
  40
end

@doc """
any_of: whether the text holds one of the needles.

    any_of("a ConfigStore b", ["x", "ConfigStore"]) #=> true
    any_of("plain", ["x", "y"]) #=> false
"""
def any_of(text, needles)
  not is_empty(filter((n) -> includes(text, n), needles))
end

@doc """
rust_env: whether a Rust line reads a setting from the environment.

    rust_env("std::env::var(port_name)") #=> true
    rust_env("env::var_os(dir_name)") #=> true
    rust_env("env::var(HOME)") #=> false
    rust_env("env::vars()") #=> false
"""
def rust_env(line)
  any_of(line, %w[env::var( env::var_os(]) and not any_of(line, env_exempt)
end

@doc """
rust_parse: whether a Rust line parses a config document outside the model.

    rust_parse("let c: C = serde_yaml::from_str(&s)?;") #=> true
    rust_parse("serde_norway::from_reader(f)") #=> true
    rust_parse("toml::from_str(&s)") #=> true
    rust_parse("figment::Figment::new()") #=> true
    rust_parse("serde_json::from_str(&s)") #=> false
"""
def rust_parse(line)
  any_of(
    line,
    %w[serde_yaml::from_ serde_norway::from_ toml::from_str figment::Figment]
  )
end

@doc """
rust_restart_store: whether a Rust line loads shikumi's store the way before the model: load once, or load and watch.

    rust_restart_store("let s = ConfigStore::load(&p)?;") #=> true
    rust_restart_store("let s: ConfigStore<C> = Store::<C>::load(&p)?;") #=> true
    rust_restart_store("Store::<C>::load(&p)") #=> false
    rust_restart_store("x::load_and_watch(p, cb)") #=> true
"""
def rust_restart_store(line)
  any_of(line, %w[ConfigStore::load( ::load_and_watch(]) or
    includes(line, ">::load(&") and includes(line, "ConfigStore")
end

@doc """
rust_fanout: whether a Rust line keeps a hand-made list of config subscribers.

    rust_fanout("subs: Vec<mpsc::Sender<Arc<Config>>>,") #=> true
    rust_fanout("tx: mpsc::Sender<Arc<Config>>,") #=> false
"""
def rust_fanout(line)
  includes(line, "Vec<mpsc::Sender<Arc<")
end

test "each line probe matches its own shape and refuses its near misses"
  assert any_of("a ConfigStore b", %w[x ConfigStore])
  assert not any_of("", ["x"]) and not any_of("x", [])
  assert rust_env("let p = env::var_os(\"PORT\");")
  assert not rust_env("let h = env::var(\"XDG_CONFIG_HOME\");")
  assert rust_parse("figment::Figment::from(Toml::file(p))")
  assert not rust_parse("serde_json::from_str(&s)")
  assert rust_restart_store("ConfigStore::<C>::load_and_watch(p, cb)")
  assert not rust_restart_store("let s = Store::<C>::load(&p)?;")
  assert rust_restart_store("let s: ConfigStore<C> = Store::<C>::load(&p)?;")
  assert rust_fanout("subs: Vec<mpsc::Sender<Arc<C>>>,")
  assert not rust_fanout("subs: Vec<Sender<C>>,")
end

@doc """
blue_getenv: whether a blue line reads the environment.

    blue_getenv("port = getenv(name, default)") #=> true
    blue_getenv("port = settle(model)") #=> false
"""
def blue_getenv(line)
  includes(line, "getenv(")
end

test "blue_getenv matches a getenv call and not a word that only holds getenv"
  assert blue_getenv("x = getenv(\"A\", nil)")
  assert not blue_getenv("x = getenv_names")
end

@doc """
rules: each rule with the files it reads (`ext`, and `config` when the path must hold `config`), the needles that let a file be skipped unread line by line, and its line test.

    map((r) -> r[:name], rules) #=> %w[rust-env rust-parse rust-restart-store rust-fanout blue-getenv]
"""
def rules()
  [
    {
      name: "rust-env",
      ext: ".rs",
      config: false,
      needles: ["env::var"],
      hit: rust_env
    },
    {
      name: "rust-parse",
      ext: ".rs",
      config: true,
      needles: %w[
        serde_yaml::from_
        serde_norway::from_
        toml::from_str
        figment::Figment
      ],
      hit: rust_parse
    },
    {
      name: "rust-restart-store",
      ext: ".rs",
      config: false,
      needles: %w[ConfigStore ::load_and_watch(],
      hit: rust_restart_store
    },
    {
      name: "rust-fanout",
      ext: ".rs",
      config: true,
      needles: ["Vec<mpsc::Sender<Arc<"],
      hit: rust_fanout
    },
    {
      name: "blue-getenv",
      ext: ".b",
      config: false,
      needles: ["getenv("],
      hit: blue_getenv
    }
  ]
end

test "each rule's line test is its probe, and its needles let a matching line through"
  hits = map((r) -> [r[:name], r[:hit]("#{first(r[:needles])}(x)")], rules)
  assert size(rules) == 5
  assert map((r) -> r[:ext], rules) == %w[.rs .rs .rs .rs .b]
  assert member?(["blue-getenv", true], hits)
  assert member?(["rust-fanout", true], hits)
end

test "a rule applies to its extension, and a config rule only under a config path"
  fanout = rules[3]
  assert applies(fanout, "src/config/subs.rs")
  assert not applies(fanout, "src/subs.rs")
  assert not applies(rules[4], "src/main.rs")
  assert applies(rules[4], "lib/app.b")
end

@doc """
applies: whether a rule reads the file at a repository-relative path.

    applies(first(rules), "src/main.rs") #=> true
    applies(first(rules), "src/main.b") #=> false
    applies(rules[1], "src/main.rs") #=> false
    applies(rules[1], "src/config/load.rs") #=> true
"""
def applies(rule, rel)
  ends_with?(rel, rule[:ext]) and (not rule[:config] or includes(rel, "config"))
end

@doc """
rule_counts: how many lines of one file each rule matches, the rules that match none left out.

    rule_counts("src/config.rs", "") #=> []
    rule_counts("src/config.rs", "a = toml::from_str(&s);\nb = toml::from_str(&t);") #=> [{rule: "rust-parse", size: 2}]
    rule_counts("lib/app.b", "x = getenv(name, nil)") #=> [{rule: "blue-getenv", size: 1}]
"""
def rule_counts(rel, text)
  due = filter((r) -> applies(r, rel) and any_of(text, r[:needles]), rules)
  if is_empty(due)
    []
  else
    ls = lines(text)
    filter(
      (c) -> c[:size] > 0,
      map((r) -> {rule: r[:name], size: size(filter(r[:hit], ls))}, due)
    )
  end
end

test "rule_counts counts lines per rule, leaves out a rule a needle matched but no line did, and reads no rule off its extension"
  assert rule_counts(
    "src/main.rs",
    join_lines(["env::var(\"A\")", "env::var(\"HOME\")", "fn x() {}"])
  ) == [{rule: "rust-env", size: 1}]
  assert rule_counts("src/main.rs", "env::var(\"HOME\")") == []
  assert rule_counts("src/main.py", "env::var(\"A\")") == []
end

@doc """
waiver: the reason a file gives for its waiver, or nil when it gives none: the text after `live-config-waiver:` on its line, trimmed, and nil when that is empty.

    waiver("// live-config-waiver: reads the boot token before any store exists\nfn main() {}") #=> "reads the boot token before any store exists"
    waiver("// live-config-waiver:\nfn main() {}") #=> nil
    waiver("fn main() {}") #=> nil
"""
def waiver(text)
  if includes(text, WAIVER)
    rest = lines(after_first(text, WAIVER))
    reason = if is_empty(rest)
      ""
    else
      trim(first(rest))
    end
    if reason == ""
      nil
    else
      reason
    end
  end
end

@doc """
skipped_dir: whether the walk leaves a directory out by its name.

    skipped_dir("tests") #=> true
    skipped_dir("target") #=> true
    skipped_dir("vendor") #=> true
    skipped_dir("node_modules") #=> true
    skipped_dir("result-bin") #=> true
    skipped_dir(".direnv") #=> true
    skipped_dir("src") #=> false
"""
def skipped_dir(name)
  member?(name, %w[tests target vendor node_modules]) or
    starts_with?(name, "result") or
    starts_with?(name, ".")
end

test "the walk skips tests, vendor, targets, results and hidden trees, and reads only non-test rust and blue sources"
  assert map(
    skipped_dir,
    %w[tests target vendor node_modules result .git src lib]
  ) == [true, true, true, true, true, true, false, false]
  assert map(
    source_file,
    %w[main.rs app.b load_test.rs app_test.b flake.nix]
  ) == [true, true, false, false, false]
end

@doc """
source_file: whether the walk reads a file by its name: a `.rs` or `.b` file that is not a test.

    source_file("main.rs") #=> true
    source_file("app.b") #=> true
    source_file("load_test.rs") #=> false
    source_file("README.md") #=> false
"""
def source_file(name)
  (ends_with?(name, ".rs") or ends_with?(name, ".b")) and
    not includes(name, "_test")
end

@doc """
finding: one rule's count over one file, keyed `<rule>::<repo>/<file>`.

    finding("rust-env", "ukai", "src/main.rs", 2) #=> {key: "rust-env::ukai/src/main.rs", size: 2}
"""
def finding(rule, repo, rel, n)
  {key: "#{rule}::#{repo}/#{rel}", size: n}
end

@doc """
blind: a place the gate could not read, and why; it has no size.

    blind("walk::ukai", "permission denied") #=> {key: "walk::ukai", blind: "permission denied"}
"""
def blind(key, why)
  {key:, blind: why}
end

@doc """
repo_of: the repository a finding's key names.

    repo_of("rust-env::ukai/src/main.rs") #=> "ukai"
    repo_of("walk::ukai") #=> "ukai"
"""
def repo_of(key)
  before_first(after_first(key, "::"), "/")
end

test "repo_of reads the repository out of a finding and a blind place alike"
  assert repo_of(finding("rust-env", "ukai", "src/a.rs", 1)[:key]) == "ukai"
  assert repo_of(blind("read::sodan/src/a.rs", "x")[:key]) == "sodan"
  assert blind("k", "why") == {key: "k", blind: "why"}
end

@doc """
files_under: the source files under a directory, each `{path:}`, the skipped trees left out; a directory that cannot be listed, or a tree past depth_limit, is one `{blind:}` entry with its reason.

    files_under("/nonexistent/fleet", 0)[0][:blind] != nil #=> true
"""
def files_under(dir, depth)
  if depth > depth_limit
    [{blind: "deeper than #{to_s(depth_limit)} levels at #{dir}"}]
  else
    flat_map(
      ls(dir),
      fn(p)
        name = path_basename(p)
        if is_dir?(p)
          if skipped_dir(name)
            []
          else
            files_under(p, depth + 1)
          end
        elsif source_file(name)
          [{path: p}]
        else
          []
        end
      end
    )
  end
rescue e
  [{blind: "#{dir}: #{e.message}"}]
end

test "files_under lists the sources of a tree, leaves skipped trees and non-sources out, and is blind past the depth limit"
  root = tree(
    scratch("files"),
    [%w[src/a.rs x], %w[src/b.md x], %w[tests/c.rs x]]
  )
  assert map((f) -> path_basename(f[:path]), files_under(root, 0)) == ["a.rs"]
  assert files_under(root, depth_limit + 1)[0][:blind] != nil
  rm_rf(root)
end

@doc """
read_text reads a file as text, `{text:}`, or answers `{blind:}` with the reason it could not.

    read_text("/nonexistent/fleet/a.rs")[:blind] != nil #=> true
"""
def read_text(path)
  {text: read_file(path)}
rescue e
  {blind: e.message}
end

@doc """
file_findings measures one file of a repository: a blind finding when it cannot be read, its waiver when it holds one, else one finding per rule that matches its lines.

    file_findings("ukai", "/nonexistent", "/nonexistent/src/main.rs")[0][:key] #=> "read::ukai/src/main.rs"
"""
def file_findings(repo, dir, path)
  rel = after_first(path, "#{dir}/")
  got = read_text(path)
  if got[:blind] != nil
    [blind("read::#{repo}/#{rel}", got[:blind])]
  else
    reason = waiver(got[:text])
    if reason != nil
      [{waiver: "#{repo}/#{rel}", reason:}]
    else
      map(
        (c) -> finding(c[:rule], repo, rel, c[:size]),
        rule_counts(rel, got[:text])
      )
    end
  end
end

test "read_text answers the text of a file, and file_findings turns it into findings or a waiver"
  root = tree(
    scratch("file"),
    [
      ["ukai/src/a.rs", "env::var(\"A\")"],
      ["ukai/src/w.rs", join_lines(["// #{WAIVER} boot", "env::var(\"A\")"])]
    ]
  )
  dir = path_join(root, "ukai")
  assert read_text(path_join(dir, "src/a.rs")) == {text: "env::var(\"A\")"}
  assert file_findings("ukai", dir, path_join(dir, "src/a.rs")) ==
    [finding("rust-env", "ukai", "src/a.rs", 1)]
  assert file_findings("ukai", dir, path_join(dir, "src/w.rs")) ==
    [{waiver: "ukai/src/w.rs", reason: "boot"}]
  rm_rf(root)
end

@doc """
repo: every finding, blind place and waiver of one repository `name` under `root`; a model repository yields none.

    repo("/nonexistent/fleet", "shikumi") #=> []
    repo("/nonexistent/fleet", "ukai")[0][:key] #=> "walk::ukai"
"""
def repo(root, name)
  dir = path_join(root, name)
  if member?(name, model_repos)
    []
  elsif not is_dir?(dir)
    [blind("walk::#{name}", "#{dir} is not a directory")]
  else
    flat_map(
      files_under(dir, 0),
      fn(f)
        if f[:blind] != nil
          [blind("walk::#{name}", f[:blind])]
        else
          file_findings(name, dir, f[:path])
        end
      end
    )
  end
end

@doc """
worktree?: whether a directory is a git worktree of a repository checked out elsewhere: its `.git` is a file naming `<repo>/.git/worktrees/<name>`. A fleet walk judges the repository once, at its own checkout, so a worktree beside it is not a second repository.

    worktree?("/nonexistent/wt") #=> false
"""
def worktree?(dir)
  dot = path_join(dir, ".git")
  is_file?(dot) and includes(read_file(dot), "/.git/worktrees/")
rescue _e
  false
end

@doc """
repos: the repository directories directly under a fleet root, hidden ones and worktrees left out, sorted.

    repos("/nonexistent/fleet") #=> []
"""
def repos(root)
  map(
    path_basename,
    filter(
      fn(p)
        is_dir?(p) and
          not starts_with?(path_basename(p), ".") and
          not worktree?(p)
      end,
      ls(root)
    )
  )
rescue _e
  []
end

test "a model repository yields nothing, a worktree folder is not a repository, and repos lists the rest sorted"
  base = scratch("repos")
  root = tree(
    base,
    [
      ["zeta/a.b", "x = getenv(\"A\")"],
      ["alpha/a.b", "x = getenv(\"A\")"],
      ["shikumi/a.rs", "env::var(\"A\")"],
      ["alpha.wt/.git", "gitdir: #{base}/alpha/.git/worktrees/alpha.wt"],
      [".cache/a.b", "x = getenv(\"A\")"]
    ]
  )
  assert member?("shikumi", model_repos)
  assert repo(root, "shikumi") == []
  assert repo(root, "alpha") == [finding("blue-getenv", "alpha", "a.b", 1)]
  assert worktree?(path_join(root, "alpha.wt"))
  assert not worktree?(path_join(root, "alpha"))
  assert repos(root) == %w[alpha shikumi zeta]
  rm_rf(root)
end

@doc """
fleet: every finding, blind place and waiver under a fleet root, one repository per directory directly under it. A root that is absent, unreadable or holds no repository is one blind finding.

    fleet("/nonexistent/fleet") #=> [blind("root::/nonexistent/fleet", "absent, unreadable or holding no repository")]
"""
def fleet(root)
  names = repos(root)
  if is_empty(names)
    [blind("root::#{root}", "absent, unreadable or holding no repository")]
  else
    flat_map(names, (n) -> repo(root, n))
  end
end

@doc """
findings: the counted findings of a measure, its blind places and waivers left out.

    findings([{key: "a", size: 1}, blind("b", "x"), {waiver: "r/f", reason: "y"}]) #=> [{key: "a", size: 1}]
"""
def findings(measured)
  measured_with(measured, :size)
end

@doc """
blinds: the blind places of a measure.

    blinds([{key: "a", size: 1}, blind("b", "x")]) #=> [blind("b", "x")]
"""
def blinds(measured)
  measured_with(measured, :blind)
end

@doc """
waivers: the waivers of a measure.

    waivers([{key: "a", size: 1}, {waiver: "r/f", reason: "y"}]) #=> [{waiver: "r/f", reason: "y"}]
"""
def waivers(measured)
  measured_with(measured, :waiver)
end

@doc """
measured_with: the measures carrying a value for a field - the one shape
behind findings, blinds and waivers (the duplicate-shape ratchet moved
this group to one word).

    measured_with([{key: "a", size: 1}, blind("b", "x")], :blind) #=> [blind("b", "x")]
"""
def measured_with(measured, key)
  filter((m) -> get(m, key) != nil, measured)
end

test "measured_with keeps the measures that carry the field, whichever kind they are"
  m = [finding("r", "a", "f", 1), blind("b", "x"), {waiver: "r/f", reason: "y"}]
  assert measured_with(m, :waiver) == [{waiver: "r/f", reason: "y"}]
  assert measured_with(m, :size) == [finding("r", "a", "f", 1)]
  assert measured_with(m, :absent) == []
end

@doc """
totals: the summed size of the findings per rule, in rules order, every rule present.

    totals([finding("rust-env", "a", "x.rs", 2), finding("rust-env", "b", "y.rs", 1)])[0] #=> {rule: "rust-env", size: 3}
"""
def totals(measured)
  map(
    fn(r)
      mine = filter(
        (m) -> starts_with?(m[:key], "#{r[:name]}::"),
        findings(measured)
      )
      {rule: r[:name], size: reduce((a, m) -> a + m[:size], 0, mine)}
    end,
    rules
  )
end

@doc """
tree writes each `[path, text]` pair under a root, making the directories it needs, and answers the root: the fleet a test walks.

    read_file(path_join(tree(scratch("doc"), [["r/a.rs", "fn main() {}"]]), "r/a.rs")) #=> "fn main() {}"
"""
def tree(root, files)
  map(
    fn(f)
      path = path_join(root, f[0])
      mkdir_p(path_dirname(path))
      write_file(path, f[1])
    end,
    files
  )
  root
end

@doc """
scratch is a fresh temporary directory for one test, named by its tag.

    includes(scratch("doc"), "settei-gate-doc") #=> true
"""
def scratch(tag)
  temp_dir("settei-gate-#{tag}")
end

test "a fleet walk counts each rule per file, skips tests, vendor, targets, hidden and model trees, and lists a waiver"
  root = tree(
    scratch("walk"),
    [
      [
        "ukai/src/main.rs",
        join_lines(
          [
            "let a = env::var(\"UKAI_PORT\");",
            "let h = env::var(\"HOME\");",
            "let b = env::var_os(\"UKAI_DIR\");"
          ]
        )
      ],
      [
        "ukai/src/config/load.rs",
        join_lines(
          [
            "let c = serde_yaml::from_str(&s)?;",
            "subs: Vec<mpsc::Sender<Arc<C>>>,"
          ]
        )
      ],
      ["ukai/src/store.rs", "let s = ConfigStore::load(&p)?;"],
      ["ukai/src/home.rs", "let h = env::var(\"HOME\");"],
      ["ukai/src/parse.rs", "let c = serde_yaml::from_str(&s)?;"],
      ["ukai/tests/it.rs", "env::var(\"X\")"],
      ["ukai/src/load_test.rs", "env::var(\"X\")"],
      ["ukai/target/debug/x.rs", "env::var(\"X\")"],
      ["ukai/vendor/dep/lib.rs", "env::var(\"X\")"],
      ["ukai/.direnv/x.rs", "env::var(\"X\")"],
      ["ukai/result/x.rs", "env::var(\"X\")"],
      ["ukai/node_modules/x.rs", "env::var(\"X\")"],
      [
        "ukai/src/boot.rs",
        join_lines(
          [
            "// live-config-waiver: the boot token precedes every store",
            "env::var(\"TOKEN\")"
          ]
        )
      ],
      [
        "arnes/app.b",
        join_lines(["x = getenv(\"A\", nil)", "y = getenv(\"B\", nil)"])
      ],
      ["shikumi/src/lib.rs", "env::var(\"X\")"],
      [".hidden/src/lib.rs", "env::var(\"X\")"]
    ]
  )
  got = fleet(root)
  assert sort_keyed((m) -> m[:key], findings(got)) ==
    [
      finding("blue-getenv", "arnes", "app.b", 2),
      finding("rust-env", "ukai", "src/main.rs", 2),
      finding("rust-fanout", "ukai", "src/config/load.rs", 1),
      finding("rust-parse", "ukai", "src/config/load.rs", 1),
      finding("rust-restart-store", "ukai", "src/store.rs", 1)
    ]
  assert blinds(got) == []
  assert waivers(got) ==
    [
      {
        waiver: "ukai/src/boot.rs",
        reason: "the boot token precedes every store"
      }
    ]
  assert map((t) -> t[:size], totals(got)) == [2, 1, 1, 1, 2]
  rm_rf(root)
end

test "a walk deeper than the limit is blind, never a short count"
  deep = reduce((p, _i) -> "#{p}/d", "ukai", range(0, depth_limit + 2))
  root = tree(scratch("deep"), [["#{deep}/x.rs", "env::var(\"X\")"]])
  got = fleet(root)
  assert findings(got) == []
  assert map((b) -> b[:key], blinds(got)) == ["walk::ukai"]
  rm_rf(root)
end

test "an empty root is blind"
  root = scratch("empty")
  mkdir_p(root)
  assert map((b) -> b[:key], blinds(fleet(root))) == ["root::#{root}"]
  rm_rf(root)
end

test "a waiver marker with no reason after it waives nothing"
  assert waiver("fn main() {} // live-config-waiver:").nil?
end

test "a file that is not text is blind, never a zero"
  root = tree(scratch("bytes"), [["ukai/src/ok.rs", "fn main() {}"]])
  write_bytes(path_join(root, "ukai/src/bad.rs"), [255, 254, 10])
  got = fleet(root)
  assert map((b) -> b[:key], blinds(got)) == ["read::ukai/src/bad.rs"]
  assert findings(got) == []
  rm_rf(root)
end

test "a fleet walk judges a repository once: a worktree folder beside it is not a second repository"
  base = scratch("worktree")
  root = tree(
    base,
    [
      ["nix/a.b", "x = getenv(\"A\")"],
      ["nix/.git/HEAD", "ref: refs/heads/main"],
      ["nix.wt-chart/a.b", "x = getenv(\"A\")"],
      [
        "nix.wt-chart/.git",
        unlines(["gitdir: #{base}/nix/.git/worktrees/nix.wt-chart"])
      ],
      ["sub/b.b", "y = getenv(\"B\")"],
      ["sub/.git", unlines(["gitdir: ../.git/modules/sub"])]
    ]
  )
  keys = map((f) -> f[:key], findings(fleet(root)))
  assert size(keys) == 2
  assert member?("blue-getenv::nix/a.b", keys)
  assert member?("blue-getenv::sub/b.b", keys)
  rm_rf(root)
end
