@moduledoc """
settei::presence (在) — model presence, the model-socket contract's `ModelPresence` (revision 1.2): which model hosts a program can reach, found by passive probes, and the feature gates read over it. `detect(config, env, stat, read)` reads only the environment names the config names and the metadata of the files it names: a key file is asked whether it exists and is readable, never for its bytes, and `ANTHROPIC_API_KEY` is never a source. `gate(feature, presence)` answers `open` or `closed` by the contract's six gate rules, in order. Active probes are not built: every presence this level reports ran passive probes only. settei's `:detected` layer is the door a program's core model reaches this through (`settei::presence_group`).

    gate({"needs" => "none"}, detect({"enabled" => false}, (_n) -> nil, (_p) -> :absent)) #=> "closed"
"""

use("fairu", [:fixture])
use("moji", [:lines])
use("retsu", %i[first flat_map size])

@doc """
SESSION is the host a Claude Code parent process shows as; `needs: any` never counts it.

    SESSION #=> "claude-code-session"
"""
SESSION = "claude-code-session"

@doc """
SESSION_ENV is the environment name that declares a Claude Code session when it reads `1`.

    SESSION_ENV #=> "CLAUDECODE"
"""
SESSION_ENV = "CLAUDECODE"

@doc """
UNSOURCED is the environment name presence never reads, whatever a config names: a key in the environment is not a presence source.

    UNSOURCED #=> "ANTHROPIC_API_KEY"
"""
UNSOURCED = "ANTHROPIC_API_KEY"

@doc """
CLAUDE_MODELS is the model list a claude host reports when its config names none.

    CLAUDE_MODELS #=> ["claude-opus-5-5"]
"""
CLAUDE_MODELS = ["claude-opus-5-5"]

@doc """
PASSIVE is the probe settings every detection reports: passive probes ran, active ones did not.

    PASSIVE #=> {"passive" => true, "active" => false}
"""
PASSIVE = {"passive" => true, "active" => false}

@doc """
host_env is the environment reader detect uses when it is given none: the process environment, by name.

    host_env("SETTEI_PRESENCE_UNSET_NAME") #=> nil
"""
def host_env(name)
  getenv(name)
end

@doc """
file_state is a file's state as a probe may know it, never its bytes: `:absent` when nothing is there, `:readable` when it opens, `:unreadable` otherwise. It opens the file and reads zero bytes; detect uses it when it is given no stat.

    file_state("/nonexistent/settei/presence") #=> :absent
"""
def file_state(path)
  opened = read_bytes(path, 0, 0) != nil rescue false
  if not path_exists(path)
    :absent
  elsif opened
    :readable
  else
    :unreadable
  end
end

@doc """
read_json is the routes-file reader detect uses when it is given none: the file's text read as JSON.

    read_json("/nonexistent/settei/routes.json") rescue :unread #=> :unread
"""
def read_json(path)
  json_read(read_file(path))
end

@doc """
on? is whether a probe config is switched on: every probe is, unless its `enabled` is false.

    on?({"enabled" => false}) #=> false
    on?(nil) #=> true
"""
def on?(c)
  c.nil? or c["enabled"] != false
end

@doc """
host is one host's presence row with only the fields that hold a value.

    host("socket", "absent", {}) #=> {"host" => "socket", "state" => "absent"}
"""
def host(name, state, fields)
  reduce(
    fn(acc, e)
      if e[1].nil?
        acc
      else
        assoc(acc, e[0], e[1])
      end
    end,
    {"host" => name, "state" => state},
    map_entries(fields)
  )
end

@doc """
source is a presence source: where a signal came from, by reference and never by value.

    source("env", "MODEL_SOCKET_URL") #=> {"kind" => "env", "ref" => "MODEL_SOCKET_URL"}
"""
def source(kind, ref)
  {"kind" => kind, "ref" => ref}
end

@doc """
grades_of is the grades a routes document lists: the sorted union of each route row's grades when `routes` is a list, none when it is a map.

    grades_of({"routes" => [{"grades" => %w[ergo frontier]}, {"grades" => ["claude"]}]}) #=> %w[claude ergo frontier]
    grades_of({"routes" => {"*" => {}}}) #=> []
"""
def grades_of(doc)
  routes = doc["routes"]
  if list?(routes)
    sort_keyed(
      (g) -> g,
      distinct(flat_map(routes, (r) -> map?(r) and r["grades"] or []))
    )
  else
    []
  end
end

@doc """
env_signal is the value an environment name holds for a probe: nil when it is unset, empty, unnamed or `ANTHROPIC_API_KEY`.

    env_signal("U", (_n) -> "nats://s") #=> "nats://s"
    env_signal(UNSOURCED, (_n) -> "k") #=> nil
"""
def env_signal(name, env)
  if name != nil and name != UNSOURCED
    v = env(name)
    if v != nil and v != ""
      v
    end
  end
end

@doc """
socket_host is the socket's row: a readable routes file declares it with that file's grades, an unreadable one is blind, else its endpoint name in the environment declares it with no grades, else it is absent; nil when its probe is off.

    socket_host({"endpointEnv" => "U"}, (_n) -> "nats://s", (_p) -> :absent, (_p) -> nil)["state"] #=> "declared"
"""
def socket_host(c, env, stat, read)
  s = c or {}
  routes = s["routesFile"]
  seen = if routes != nil
    stat(routes)
  else
    :absent
  end
  if not on?(s)
    nil
  elsif seen == :unreadable
    host(
      "socket",
      "blind",
      {"source" => source("file", routes), "reason" => "routes file unreadable"}
    )
  elsif seen == :readable
    doc = read(routes) rescue nil
    if map?(doc)
      host(
        "socket",
        "declared",
        {"grades" => grades_of(doc), "source" => source("file", routes)}
      )
    else
      host(
        "socket",
        "blind",
        {
          "source" => source("file", routes),
          "reason" => "routes file does not read as JSON"
        }
      )
    end
  elsif env_signal(s["endpointEnv"], env) != nil
    host(
      "socket",
      "declared",
      {"grades" => [], "source" => source("env", s["endpointEnv"])}
    )
  else
    host("socket", "absent", {})
  end
end

@doc """
claude_host is the claude host's row: its key file readable declares it (a sops source when the config names a key ref, the file otherwise), unreadable is blind, missing is absent; the file's bytes are never read, and nil when its probe is off.

    claude_host({"keyFile" => "/k"}, (_p) -> :readable)["source"] #=> {"kind" => "file", "ref" => "/k"}
"""
def claude_host(c, stat)
  cc = c or {}
  key = cc["keyFile"]
  via = cc["via"] or "socket"
  seen = if key != nil
    stat(key)
  else
    :absent
  end
  if not on?(cc)
    nil
  elsif seen == :readable
    host(
      "claude",
      "declared",
      {
        "via" => via,
        "models" => cc["models"] or CLAUDE_MODELS,
        "source" => if cc["keyRef"] != nil
          source("sops", cc["keyRef"])
        else
          source("file", key)
        end
      }
    )
  elsif seen == :unreadable
    host(
      "claude",
      "blind",
      {
        "via" => via,
        "source" => source("file", key),
        "reason" => "key file unreadable"
      }
    )
  else
    host("claude", "absent", {"via" => via})
  end
end

@doc """
session_host is the Claude Code session's row: declared when `CLAUDECODE` reads `1`, absent otherwise; nil when its probe is off.

    session_host(nil, (_n) -> "1")["state"] #=> "declared"
"""
def session_host(c, env)
  if not on?(c)
    nil
  elsif env(SESSION_ENV) == "1"
    host(SESSION, "declared", {"source" => source("env", SESSION_ENV)})
  else
    host(SESSION, "absent", {})
  end
end

@doc """
detect is a program's model presence from its presence config by passive probes: the socket, claude and the Claude Code session, in that order, each omitted when its probe is off, and the config's feature gates passed through. Presence switched off probes nothing. env reads a name, stat a file's state and read a routes file; each defaults to the host's.

    detect({"socket" => {"endpointEnv" => "U"}, "claude" => {"enabled" => false}, "claudeCodeSession" => {"enabled" => false}}, (_n) -> "nats://s", (_p) -> :absent)["hosts"] #=> [{"host" => "socket", "state" => "declared", "grades" => [], "source" => {"kind" => "env", "ref" => "U"}}]
"""
def detect(config, env?, stat?, read?)
  c = config or {}
  look = env or host_env
  seen = stat or file_state
  load = read or read_json
  base = {"enabled" => on?(c), "probes" => PASSIVE, "hosts" => []}
  if not on?(c)
    base
  else
    found = assoc(
      base,
      "hosts",
      filter(
        (h) -> h != nil,
        [
          socket_host(c["socket"], look, seen, load),
          claude_host(c["claude"], seen),
          session_host(c["claudeCodeSession"], look)
        ]
      )
    )
    if c["features"] != nil
      assoc(found, "features", c["features"])
    else
      found
    end
  end
end

@doc """
config_of is the contract's presence config from the values a program settled for settei's presence group (`settei::presence_group`): its switch and each probe's switch and settings.

    config_of({enabled: true, claude: {key_file: "/k"}})["claude"]["keyFile"] #=> "/k"
"""
def config_of(values)
  v = values or {}
  socket = v[:socket] or {}
  claude = v[:claude] or {}
  session = v[:claude_code_session] or {}
  {
    "enabled" => v[:enabled] == true,
    "socket" => {
      "enabled" => socket[:enabled] != false,
      "endpointEnv" => socket[:endpoint_env],
      "routesFile" => socket[:routes_file]
    },
    "claude" => {
      "enabled" => claude[:enabled] != false,
      "keyFile" => claude[:key_file],
      "keyRef" => claude[:key_ref],
      "via" => claude[:via]
    },
    "claudeCodeSession" => {"enabled" => session[:enabled] != false}
  }
end

@doc """
of is the model presence of a program's settled presence group: detect over config_of, with the readers given or the host's. A group left off is presence off, probing nothing.

    of({enabled: false})["enabled"] #=> false
"""
def of(values, env?, stat?, read?)
  detect(config_of(values), env, stat, read)
end

@doc """
host_named is the contract's host name for a presence group's key: `claude_code_session` is `claude-code-session`.

    host_named(:claude_code_session) #=> "claude-code-session"
    host_named(:socket) #=> "socket"
"""
def host_named(key)
  replace(to_s(key), "_", "-")
end

@doc """
host_state is the state detection finds for the host whose `state` knob sits at a path of a settled record, its group two steps up; nil when the group is off or the host's probe is.

    host_state({models: {enabled: true, socket: {enabled: false}, claude: {enabled: false}}}, (_n) -> "1", %i[models claude_code_session state], {}) #=> "declared"
"""
def host_state(settled, env, at, readers)
  group = take(size(at) - 2, at)
  values = reduce(
    fn(acc, k)
      if map?(acc)
        get(acc, k)
      end
    end,
    settled,
    group
  )
  found = of(values, env, readers[:stat], readers[:read])
  row = find(found["hosts"], (h) -> h["host"] == host_named(at[size(at) - 2]))
  if row != nil
    row["state"]
  end
end

@doc """
trusted? is whether a host state meets a trust level: `reachable` always meets it, `declared` only under trust `declared`, and no other state ever does.

    trusted?("declared", "declared") #=> true
    trusted?("over-budget", "declared") #=> false
"""
def trusted?(state, trust)
  state == "reachable" or state == "declared" and trust == "declared"
end

@doc """
could? is whether a host could satisfy one requirement: for `:any` every host but the session, otherwise a host whose name, grades or models hold the requirement.

    could?(:any, {"host" => SESSION}) #=> false
    could?("ergo", {"host" => "socket", "grades" => ["ergo"]}) #=> true
"""
def could?(req, h)
  if req == :any
    h["host"] != SESSION
  else
    h["host"] == req or
      member?(req, h["grades"] or []) or
      member?(req, h["models"] or [])
  end
end

@doc """
requirements is a feature's `needs` as the list of requirements the gate checks: `:any` alone for `any`, the list as given, and none for `none` or anything else.

    requirements("any") #=> [:any]
    requirements(%w[ergo claude]) #=> %w[ergo claude]
    requirements("none") #=> []
"""
def requirements(needs)
  if needs == "any"
    [:any]
  elsif list?(needs)
    needs
  else
    []
  end
end

@doc """
met? is whether some host could satisfy a requirement and its state meets the trust level.

    met?("ergo", [{"host" => "socket", "state" => "declared", "grades" => ["ergo"]}], "declared") #=> true
"""
def met?(req, hosts, trust)
  any?((h) -> could?(req, h) and trusted?(h["state"], trust), hosts)
end

@doc """
closing? is whether a feature's `closeWhen` names a host that is declared or reachable.

    closing?({"closeWhen" => [SESSION]}, [{"host" => SESSION, "state" => "declared"}]) #=> true
"""
def closing?(f, hosts)
  any?(
    fn(h)
      member?(h["host"], f["closeWhen"] or []) and
        member?(h["state"], %w[declared reachable])
    end,
    hosts
  )
end

@doc """
satisfied? is whether a feature's requirements are met: every one under `match: all` (the default), one under `match: any`; no requirements is never satisfied.

    satisfied?({"needs" => %w[ergo claude], "match" => "any"}, [{"host" => "claude", "state" => "reachable"}]) #=> true
"""
def satisfied?(f, hosts)
  reqs = requirements(f["needs"])
  trust = f["trust"] or "reachable"
  ok? = (r) -> met?(r, hosts, trust)
  if reqs == []
    false
  elsif f["match"] == "any"
    any?(ok?, reqs)
  else
    every?(ok?, reqs)
  end
end

@doc """
blinded? is whether a host that could have satisfied an unmet requirement is blind, so the gate cannot tell closed from unseen.

    blinded?({"needs" => ["claude"]}, [{"host" => "claude", "state" => "blind"}]) #=> true
"""
def blinded?(f, hosts)
  trust = f["trust"] or "reachable"
  any?(
    fn(r)
      not met?(r, hosts, trust) and
        any?((h) -> could?(r, h) and h["state"] == "blind", hosts)
    end,
    requirements(f["needs"])
  )
end

@doc """
gate is a feature's gate over a presence value, `open` or `closed`, by the contract's rules in order: presence off takes `whenOff`; a `closeWhen` host declared or reachable closes; `needs: none` opens; met requirements open; an unmet gate a blind host could have met takes `whenBlind`; anything else closes.

    gate({"needs" => "any", "whenOff" => "open"}, {"enabled" => false, "hosts" => []}) #=> "open"
    gate({"needs" => ["ergo"], "trust" => "declared"}, {"enabled" => true, "hosts" => [{"host" => "socket", "state" => "declared", "grades" => ["ergo"]}]}) #=> "open"
"""
def gate(feature, presence)
  f = feature or {}
  p = presence or {}
  hosts = p["hosts"] or []
  if p["enabled"] != true
    f["whenOff"] or "closed"
  elsif closing?(f, hosts)
    "closed"
  elsif f["needs"] == "none"
    "open"
  elsif satisfied?(f, hosts)
    "open"
  elsif blinded?(f, hosts)
    f["whenBlind"] or "closed"
  else
    "closed"
  end
end

@doc """
contract_text is one vendored model-socket contract file's text, from this level's fixtures.

    size(contract_text("gate.json")) > 0 #=> true
"""
def contract_text(name)
  fixture("settei/presence", name)
end

@doc """
contract_hash is the BLAKE3 the vendored `CONTRACT.b3` records for one contract path, nil when it names none.

    size(contract_hash("vectors/gate.json")) #=> 64
"""
def contract_hash(path)
  row = find(
    lines(contract_text("CONTRACT.b3")),
    (l) -> ends_with?(l, "  #{path}")
  )
  if row != nil
    first(split(row, "  "))
  end
end

@doc """
fixture_files is a vector case's files as a stat and a reader: a path the case does not list is absent, `readable` and `unreadable` are those states, and any other value is a readable file holding it. The reader raises on a path that is not a JSON value, so a test sees any read of a key file.

    fixture_files({"/k" => "readable"})[:stat]("/k") #=> :readable
"""
def fixture_files(files)
  fs = files or {}
  {
    stat: fn(p)
      v = get(fs, p)
      if v.nil?
        :absent
      elsif v == "unreadable"
        :unreadable
      else
        :readable
      end
    end,
    read: fn(p)
      v = get(fs, p)
      if v.nil? or string?(v)
        raise(:read, "#{p}: its bytes were read")
      end
      v
    end
  }
end

@doc """
vector_problems is what a contract vector case gets wrong here: nothing when detect or gate answers the case's `expect`.

    vector_problems("gate", {"id" => "c", "presence" => {"enabled" => false, "probes" => PASSIVE, "hosts" => []}, "feature" => {"needs" => "any"}, "expect" => "closed"}) #=> []
"""
def vector_problems(kind, c)
  got = if kind == "gate"
    gate(c["feature"], c["presence"])
  else
    io = fixture_files(c["files"])
    detect(c["config"], (n) -> get(c["env"] or {}, n), io[:stat], io[:read])
  end
  typed = if kind == "gate"
    append(
      settei::presence::contract::problems_feature_gate(c["feature"]),
      settei::presence::contract::problems_model_presence(c["presence"])
    )
  else
    append(
      settei::presence::contract::problems_presence_config(c["config"]),
      settei::presence::contract::problems_model_presence(got)
    )
  end
  wrong = if got == c["expect"]
    []
  else
    ["#{c["id"]}: want #{json_write(c["expect"])}, got #{json_write(got)}"]
  end
  append(map((t) -> "#{c["id"]}: #{t}", typed), wrong)
end

test "the generated contract types are rendered from the vendored schema"
  assert settei::presence::contract::CONTRACT_DIGEST ==
    "sha256:#{digest_hex("sha256", contract_text("model-socket.schema.yaml"))}"
  assert member?("over-budget", settei::presence::contract::PRESENCE_STATE)
  assert map(
    (h) -> h["host"],
    detect({}, (_n) -> nil, (_p) -> :absent)["hosts"]
  ) == take(3, settei::presence::contract::MODEL_HOST)
end

test "the vendored vectors and schema are the contract's, byte for byte, by CONTRACT.b3"
  assert blake3_hex(contract_text("presence.json")) ==
    contract_hash("vectors/presence.json")
  assert blake3_hex(contract_text("gate.json")) ==
    contract_hash("vectors/gate.json")
  assert blake3_hex(contract_text("model-socket.schema.yaml")) ==
    contract_hash("model-socket.schema.yaml")
  assert contract_hash("vectors/none.json").nil?
end

test "every presence vector holds", {kind: :contract}
  doc = json_read(contract_text("presence.json"))
  assert doc["revision"] == settei::presence::contract::CONTRACT_REVISION and
    doc["kind"] == "presence"
  assert size(doc["cases"]) == 14
  bad = flat_map(doc["cases"], (c) -> vector_problems("presence", c))
  if bad != []
    write_stderr(unlines(bad))
  end
  assert bad == []
end

test "every gate vector holds", {kind: :contract}
  doc = json_read(contract_text("gate.json"))
  assert doc["revision"] == settei::presence::contract::CONTRACT_REVISION and
    doc["kind"] == "gate"
  assert size(doc["cases"]) == 14
  bad = flat_map(doc["cases"], (c) -> vector_problems("gate", c))
  if bad != []
    write_stderr(unlines(bad))
  end
  assert bad == []
end

test "a planted key in the environment is never read, never a source, and never in any output"
  canary = "planted-canary-not-a-key"
  asked = cell([])
  env = fn(n)
    cell_put(asked, append(cell_get(asked), [n]))
    get({"ANTHROPIC_API_KEY" => canary, "CLAUDECODE" => "1"}, n)
  end
  io = fixture_files({"/k" => "readable"})
  everything = {
    "socket" => {"endpointEnv" => UNSOURCED},
    "claude" => {"keyFile" => "/k"},
    "features" => {"f" => {"needs" => "any"}}
  }
  got = detect(everything, env, io[:stat], io[:read])
  assert not contains?(json_write(got), canary)
  assert not member?(UNSOURCED, cell_get(asked))
  assert got["hosts"][0] == {"host" => "socket", "state" => "absent"}
  assert gate({"needs" => "any", "trust" => "declared"}, got) == "open"
end

test "the default readers: stat never reads bytes, an absent routes file reads as nothing, and host_env reads the process"
  assert file_state("/nonexistent/settei/presence") == :absent
  dir = temp_dir("settei-presence")
  key = path_join(dir, "api-key")
  write_file(key, "planted-canary-not-a-key")
  assert file_state(key) == :readable
  routes = path_join(dir, "routes.json")
  write_file(routes, "{\"routes\": [{\"grades\": [\"ergo\"]}]}")
  assert read_json(routes) == {"routes" => [{"grades" => ["ergo"]}]}
  got = detect(
    {"socket" => {"routesFile" => routes}, "claude" => {"keyFile" => key}},
    (_n) -> nil
  )
  assert map((h) -> h["state"], got["hosts"]) == %w[declared declared absent]
  assert not contains?(json_write(got), "planted-canary-not-a-key")
  assert host_env("SETTEI_PRESENCE_UNSET_NAME").nil?
end

test "a routes file that does not read as JSON is blind, and an empty or unnamed endpoint is no signal"
  io = fixture_files({"/r" => %w[not a map]})
  s = socket_host({"routesFile" => "/r"}, (_n) -> nil, io[:stat], io[:read])
  assert s["state"] == "blind" and
    s["reason"] == "routes file does not read as JSON"
  assert env_signal("U", (_n) -> "").nil?
  assert env_signal(nil, (_n) -> "x").nil?
  assert socket_host(
    {"enabled" => false},
    (_n) -> "x",
    io[:stat],
    io[:read]
  ).nil?
  assert socket_host(nil, (_n) -> "x", io[:stat], io[:read]) ==
    {"host" => "socket", "state" => "absent"}
  assert grades_of({"routes" => [{"class" => "*"}, "x"]}) == []
end

test "the gate's rules in order: off before closeWhen, closeWhen before needs none, met before blind"
  session = {"host" => SESSION, "state" => "declared"}
  blind = {"host" => "claude", "state" => "blind"}
  off = {"enabled" => false, "hosts" => [session]}
  on = {"enabled" => true, "hosts" => [session, blind]}
  assert gate(
    {"needs" => "none", "whenOff" => "open", "closeWhen" => [SESSION]},
    off
  ) == "open"
  assert gate({"needs" => "none", "closeWhen" => [SESSION]}, on) == "closed"
  assert gate({"needs" => "none", "closeWhen" => ["claude"]}, on) == "open"
  assert gate({"needs" => ["claude"], "whenBlind" => "open"}, on) == "open"
  assert gate(
    {"needs" => %w[claude ergo], "match" => "any", "whenBlind" => "open"},
    on
  ) == "open"
  assert gate({"needs" => ["ergo"], "whenBlind" => "open"}, on) == "closed"
  reach = {
    "enabled" => true,
    "hosts" => [
      {"host" => "socket", "state" => "reachable", "grades" => ["ergo"]},
      blind
    ]
  }
  assert gate({"needs" => ["ergo"], "whenBlind" => "closed"}, reach) == "open"
  assert gate({"needs" => %w[ergo claude], "whenBlind" => "open"}, reach) ==
    "open"
  assert gate({"needs" => %w[ergo claude]}, reach) == "closed"
  assert gate({"needs" => %w[ergo claude], "match" => "any"}, reach) == "open"
  assert gate({"needs" => []}, reach) == "closed"
  assert gate(nil, nil) == "closed"
  assert gate({"needs" => "any"}, {"hosts" => []}) == "closed"
end
