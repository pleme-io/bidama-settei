@moduledoc """
settei::live (生) — live configuration as one transaction over one versioned snapshot: the live-config reducer model (laws L1-L10), the same spec pleme-hotswap's `live` implements in Rust, held to one shared vector file.

A reducer is a pure step from its previous state and an `input` (generation, snapshot, prev, deps, changed) to `stepped(state, effects)`, or a kyohi refusal. `register` orders the reducers by their `after` lists (Kahn's algorithm, ties by name) and refuses a cycle, an unknown dependency or a duplicate. `submit` runs one transaction: it validates, prepares every due reducer (one whose `reads` saw a change, or that runs after one that ran), refuses the whole generation on any refusal, raise or step over its budget, and only then swaps the snapshot and every state together and appends a log record whose diff hides each secret. A refusal never consumes a generation number. The plan's class is the highest of hot < rebind < restart < process over the changed fields, and the machine's own effects (one rebind or restart per component, one process effect) come before each reducer's, every effect keyed by generation, subscriber and ordinal. `runner` drains effects once per key with a breaker per subscriber; `selector` memoizes a view over its slice. This level holds the machine over flat fields and knows nothing of settei's models; settei's `start` and `tick` are a blue program's door to it.

    keyed_text(keyed(1, "a", 0, intent("write", "2"))) #=> "1/a/0:intent:write:2"
"""

use("fairu", [:fixture])
use("kyohi", %i[ok ok? refusal refused value])
use("retsu", %i[enumerate first flat_map is_empty size])
use("tesuto", %i[caught raises?])

@doc """
effect is what a transaction asks the world to do once it commits: rebind or restart a component, restart the process, or a reducer's own intent.

    effect_text(restart("pool")) #=> "restart:pool"
"""
union effect =
  rebind(component)
  | restart(component)
  | process(reason)
  | intent(kind, payload)

@doc """
keyed is one effect under the key it runs once by: the generation, the subscriber that asked for it and its ordinal.

    keyed(2, "a", 0, process("x")).subscriber #=> "a"
"""
record keyed(generation, subscriber, ordinal, effect)

@doc """
plan is what a generation applies: the fields that changed, the reload class they cost, the reducers that ran and every keyed effect.

    plan(1, ["x"], :hot, [], []).class #=> :hot
"""
record plan(generation, changed, class, ran, effects)

@doc """
outcome is how a transaction ended: committed or dry_run with its plan, unchanged at the live generation, or refused_at a stage.

    outcome_kind(refused_at(3, :rate, nil, "busy")) #=> "refused"
"""
union outcome =
  committed(plan)
  | dry_run(plan)
  | unchanged(generation)
  | refused_at(generation, stage, subscriber, reason)

@doc """
change is one field's move in a log diff: its path and the values before and after, a secret shown redacted.

    change("x", "1", "2").to #=> "2"
"""
record change(path, from, to)

@doc """
entry is one log record: the generation, who caused it, the node time, the redacted diff and the outcome.

    entry(1, "test", 0, [], unchanged(0)).cause #=> "test"
"""
record entry(generation, cause, at, diff, outcome)

@doc """
input is what a reducer's step reads: the generation being built, the candidate snapshot, its previous state, the states of the reducers it runs after, and the changed paths.

    input(1, {}, nil, {}, ["x"]).changed #=> ["x"]
"""
record input(generation, snapshot, prev, deps, changed)

@doc """
view is one generation as a reader sees it: its number, the snapshot, every reducer's state and the cause.

    view(0, {"x" => "1"}, {}, "initial").n #=> 0
"""
record view(n, snapshot, states, cause)

@doc """
machine is the live-config state: the schema, the ordered reducers, the options, the live view, the applied fields, the log, recent apply times and the busy cell.

    live_generation(register([], [], {})) #=> 0
"""
record machine(schema, reducers, options, current, applied, log, applies, busy)

@doc """
outbox is the effects runner's state: the breaker threshold, pending effects, the keys done, failures and quarantined subscribers.

    outbox(2, [], {}, {}, {}).threshold #=> 2
"""
record outbox(threshold, pending, done, failures, quarantined)

@doc """
memo is a selector's state: the prefixes it reads, its function and the last slice and value.

    memo(["ui"], (g) -> g.n, nil).reads #=> ["ui"]
"""
record memo(reads, f, last)

@doc """
REDACTED is what a log diff shows in place of a secret value.

    REDACTED #=> "<redacted>"
"""
REDACTED = "<redacted>"

test "every effect and outcome arm and every record of the machine builds, and reads back its fields", {
  target: effect?
}
  assert map(
    effect_text,
    [rebind("l"), restart("p"), process("why"), intent("k", 1)]
  ) == %w[rebind:l restart:p process:why intent:k:1]
  p = plan(4, ["x"], :restart, ["a"], [keyed(4, "a", 0, restart("p"))])
  assert p.generation == 4 and p.changed == ["x"] and p.ran == ["a"]
  assert map(
    outcome_kind,
    [committed(p), dry_run(p), unchanged(3), refused_at(5, :rate, "a", "slow")]
  ) == %w[committed dry_run unchanged refused]
  c = change("auth.token", REDACTED, REDACTED)
  assert c.path == "auth.token" and c.from == "<redacted>"
  e = entry(4, "op", 9, [c], committed(p))
  assert e.at == 9 and e.diff == [c] and plan_of(e.outcome) == p
  i = input(1, {"x" => "1"}, :prev, {"a" => 1}, ["x"])
  assert i.prev == :prev and i.deps == {"a" => 1}
  v = view(2, {"x" => "1"}, {"a" => 1}, "why")
  assert v.cause == "why" and v.states == {"a" => 1}
  m = machine([], [], options_of({}), v, {}, [], [], cell(false))
  assert live_generation(m) == 2 and
    states_of(m) == {"a" => 1} and
    log_of(m) == []
  b = outbox(3, [], {}, {}, {})
  assert b.pending == [] and b.quarantined == {}
  s = memo(["ui"], (g) -> g.n, nil)
  assert s.last.nil? and s.reads == ["ui"]
end

test "an outcome answers its kind, generation and plan for every arm", {
  target: outcome?
}
  p = plan(7, ["x"], :hot, [], [])
  assert map(
    generation_of,
    [
      committed(p),
      dry_run(p),
      unchanged(6),
      refused_at(7, :validate, nil, "no")
    ]
  ) == [7, 7, 6, 7]
  assert plan_of(committed(p)) == p and plan_of(dry_run(p)) == p
  assert plan_of(refused_at(7, :validate, nil, "no")).nil?
end

@doc """
classes: the reload classes, cheapest first.

    classes #=> %i[hot rebind restart process]
"""
def classes()
  %i[hot rebind restart process]
end

@doc """
rank: a class's place in classes, refusing a name that is not a class.

    rank(:restart) #=> 2
"""
def rank(class)
  at = position(class, classes)
  if at < 0
    raise(
      :bad_option,
      "#{to_s(class)} is not a reload class; the classes are hot, rebind, restart and process"
    )
  end
  at
end

@doc """
class_named: the reload class a name spells, refusing a name that is not a class.

    class_named("rebind") #=> :rebind
"""
def class_named(text)
  hit = find(classes, (c) -> to_s(c) == to_s(text))
  if hit.nil?
    raise(
      :bad_option,
      "#{to_s(text)} is not a reload class; the classes are hot, rebind, restart and process"
    )
  end
  hit
end

test "rank and class_named place each reload class and refuse a name that is not one"
  assert map(rank, classes) == [0, 1, 2, 3]
  assert class_named(:process) == :process and class_named("hot") == :hot
  assert raises?(:bad_option, () -> rank(:warm))
  assert raises?(:bad_option, () -> class_named("warm"))
end

@doc """
rule: one schema rule: the fields under a prefix reload at a class; opts may name the component, mark the fields secret, or give a numeric hysteresis band.

    rule("net.port", :rebind, {component: "listener"})[:component] #=> "listener"
"""
def rule(prefix, class, opts?)
  o = opts or {}
  rank(class)
  {
    prefix:,
    class:,
    component: o[:component],
    secret: o[:secret] == true,
    band: o[:band]
  }
end

@doc """
under?: whether a dotted path is a prefix or lies below it; the empty prefix holds every path.

    [under?("net.port", "net"), under?("network", "net"), under?("a", "")] #=> [true, false, true]
"""
def under?(path, prefix)
  prefix == "" or path == prefix or starts_with?(path, "#{prefix}.")
end

@doc """
rule_for: the rule of the longest prefix that holds a path, the later rule on a tie, or nil.

    rule_for([rule("a", :hot), rule("a.b", :restart)], "a.b.c")[:class] #=> :restart
"""
def rule_for(schema, path)
  reduce(
    fn(best, r)
      if not under?(path, r[:prefix])
        best
      elsif best.nil? or size(r[:prefix]) >= size(best[:prefix])
        r
      else
        best
      end
    end,
    nil,
    schema
  )
end

@doc """
class_of: the reload class of a path, hot when no rule holds it.

    class_of([], "ui.theme") #=> :hot
"""
def class_of(schema, path)
  r = rule_for(schema, path)
  if r.nil?
    :hot
  else
    r[:class]
  end
end

@doc """
component_of: the component a path's change rebinds or restarts: its rule's, else the path's first segment.

    component_of([], "pool.size") #=> "pool"
"""
def component_of(schema, path)
  r = rule_for(schema, path)
  if r != nil and r[:component] != nil
    r[:component]
  else
    first(split(path, "."))
  end
end

@doc """
secret?: whether a path's rule marks it secret.

    secret?([rule("auth.token", :hot, {secret: true})], "auth.token") #=> true
"""
def secret?(schema, path)
  r = rule_for(schema, path)
  r != nil and r[:secret]
end

test "a schema rule places each path: the longest prefix wins, the later on a tie, and no rule is hot, its own component and not secret"
  schema = [
    rule("net", :rebind),
    rule("net.port", :restart, {component: "listener"}),
    rule("net.port", :process),
    rule("auth.token", :hot, {secret: true})
  ]
  assert rule("x", :hot)[:secret] == false and
    rule("x", :hot, {band: 2})[:band] == 2
  assert raises?(:bad_option, () -> rule("x", :warm))
  assert under?("net.port", "net") and
    under?("net", "net") and
    not under?("network", "net")
  assert under?("anything", "")
  assert rule_for(schema, "net.port.max")[:class] == :process
  assert rule_for(schema, "net.host")[:class] == :rebind and
    rule_for(schema, "ui").nil?
  assert class_of(schema, "net.host") == :rebind and
    class_of(schema, "ui.theme") == :hot
  assert component_of(schema, "net.host") == "net"
  assert component_of(
    [rule("net.port", :restart, {component: "listener"})],
    "net.port"
  ) == "listener"
  assert secret?(schema, "auth.token") and
    not secret?(schema, "net.port") and
    not secret?(schema, "ui")
end

@doc """
number_of: a value as a number, from a number or numeric text, nil otherwise.

    [number_of("1.5"), number_of(2), number_of("x")] #=> [1.5, 2, nil]
"""
def number_of(v)
  if number?(v)
    v
  elsif string?(v)
    to_float(v) rescue nil
  end
end

@doc """
within_band?: whether a move of a banded numeric field is smaller than its band, and so no change.

    within_band?([rule("gain", :hot, {band: 0.5})], "gain", "1.0", "1.2") #=> true
"""
def within_band?(schema, path, from, to)
  r = rule_for(schema, path)
  a = number_of(from)
  b = number_of(to)
  r != nil and
    r[:band] != nil and
    a != nil and
    b != nil and
    blue::abs(a - b) < r[:band]
end

test "a banded numeric field moves only past its band, and text that is not a number never counts as within"
  schema = [rule("gain", :hot, {band: 0.5})]
  assert number_of("2") == 2.0 and
    number_of(3) == 3 and
    number_of(nil).nil? and
    number_of("x").nil?
  assert within_band?(schema, "gain", "1.0", "1.4")
  assert not within_band?(schema, "gain", "1.0", "1.5")
  assert not within_band?(schema, "gain", "1.0", "x")
  assert not within_band?([], "gain", "1.0", "1.1")
end

@doc """
reducer: one subscriber of the machine: its name, its step and, in opts, the reducers it runs after and the field prefixes it reads (none reads every field).

    reducer("a", (i) -> stepped(i.generation), {after: ["b"]})[:after] #=> ["b"]
"""
def reducer(name, step, opts?)
  o = opts or {}
  {name:, step:, after: o[:after] or [], reads: o[:reads] or []}
end

@doc """
stepped: what a step answers when it accepts: its new state and the effects it asks for, as data.

    value(stepped(1))[:effects] #=> []
"""
def stepped(state, effects?)
  ok({state:, effects: effects or []})
end

@doc """
effect_rank: an effect's place in the order effects sort by: rebind, restart, process, intent.

    effect_rank(process("x")) #=> 2
"""
def effect_rank(e)
  case e
  when rebind(_)
    0
  when restart(_)
    1
  when process(_)
    2
  when intent(_, _)
    3
  end
end

@doc """
effect_text: an effect as one line.

    [effect_text(rebind("listener")), effect_text(intent("note", "2"))] #=> ["rebind:listener", "intent:note:2"]
"""
def effect_text(e)
  case e
  when rebind(c)
    "rebind:#{c}"
  when restart(c)
    "restart:#{c}"
  when process(r)
    "process:#{r}"
  when intent(k, p)
    "intent:#{k}:#{to_s(p)}"
  end
end

@doc """
key_text: the key an effect runs under once: generation, subscriber, ordinal.

    key_text(keyed(3, "machine", 1, restart("pool"))) #=> "3/machine/1"
"""
def key_text(k)
  "#{to_s(k.generation)}/#{k.subscriber}/#{to_s(k.ordinal)}"
end

@doc """
keyed_text is a keyed effect as one line: its key, then the effect.

    keyed_text(keyed(1, "a", 0, intent("write", "2"))) #=> "1/a/0:intent:write:2"
"""
def keyed_text(k)
  "#{key_text(k)}:#{effect_text(k.effect)}"
end

test "a reducer and its step answer, and every effect has a rank, a line and a key"
  r = reducer("a", (i) -> stepped(i.generation, [rebind("l")]))
  assert r[:after] == [] and r[:reads] == [] and r[:name] == "a"
  assert reducer("b", stepped, {after: ["a"], reads: ["ui"]})[:reads] == ["ui"]
  assert value(stepped(1)) == {state: 1, effects: []}
  assert value(r[:step](input(3, {}, nil, {}, []))) ==
    {state: 3, effects: [rebind("l")]}
  assert map(
    effect_rank,
    [intent("k", 1), process("p"), restart("r"), rebind("b")]
  ) == [3, 2, 1, 0]
  assert effect_text(process("a,b")) == "process:a,b"
  k = keyed(2, "machine", 1, restart("pool"))
  assert key_text(k) == "2/machine/1" and
    keyed_text(k) == "2/machine/1:restart:pool"
end

@doc """
order_of: the reducers in run order: Kahn's algorithm over their after lists, ties by name. A duplicate name raises :duplicate, an after naming no reducer :unknown, and a cycle :cycle, each with the names in its data.

    map((r) -> r[:name], order_of([reducer("b", stepped), reducer("a", stepped)])) #=> ["a", "b"]
"""
def order_of(reducers)
  names = map((r) -> r[:name], reducers)
  twice = find(names, (n) -> size(filter((m) -> m == n, names)) > 1)
  if twice != nil
    raise(
      :duplicate,
      "reducer #{twice} is registered twice",
      {data: {names: [twice]}}
    )
  end
  lost = find(reducers, (r) -> any?((d) -> not member?(d, names), r[:after]))
  if lost != nil
    ghost = find(lost[:after], (d) -> not member?(d, names))
    raise(
      :unknown,
      "reducer #{lost[:name]} runs after #{ghost}, which is not registered",
      {data: {names: [lost[:name], ghost]}}
    )
  end
  placed = reduce(
    fn(acc, _i)
      done = map((r) -> r[:name], acc[:done])
      ready = filter(
        (r) -> every?((d) -> member?(d, done), r[:after]),
        acc[:left]
      )
      if is_empty(ready)
        acc
      else
        pick = first(sort_keyed((r) -> r[:name], ready))
        {
          done: append(acc[:done], [pick]),
          left: filter((r) -> r[:name] != pick[:name], acc[:left])
        }
      end
    end,
    {done: [], left: reducers},
    reducers
  )
  if not is_empty(placed[:left])
    stuck = sort_keyed((n) -> n, map((r) -> r[:name], placed[:left]))
    raise(
      :cycle,
      "reducers form a cycle among: #{join(stuck, ", ")}",
      {data: {names: stuck}}
    )
  end
  placed[:done]
end

test "order_of runs reducers after their dependencies, ties by name, and refuses a duplicate, an unknown dependency and a cycle naming the reducers"
  names = (rs) -> map((r) -> r[:name], order_of(rs))
  assert names(
    [
      reducer("c", stepped, {after: ["a"]}),
      reducer("b", stepped),
      reducer("a", stepped)
    ]
  ) == %w[a b c]
  dup = [reducer("a", stepped), reducer("a", stepped)]
  assert raises?(:duplicate, () -> order_of(dup))
  assert caught(() -> order_of(dup)).data == {names: ["a"]}
  lost = [reducer("a", stepped, {after: ["ghost"]})]
  assert raises?(:unknown, () -> order_of(lost))
  assert caught(() -> order_of(lost)).data == {names: %w[a ghost]}
  loop = [
    reducer("b", stepped, {after: ["a"]}),
    reducer("a", stepped, {after: ["b"]}),
    reducer("c", stepped)
  ]
  assert raises?(:cycle, () -> order_of(loop))
  assert caught(() -> order_of(loop)).data == {names: %w[a b]}
end

@doc """
options_of: a machine's options with their defaults: enabled, a prepare budget of 2000 ms, no rate limit, no validator, the snapshot as its own fields.

    options_of({})[:budget_ms] #=> 2000
"""
def options_of(opts)
  o = opts or {}
  {
    enabled: o[:enabled] != false,
    budget_ms: o[:budget_ms] or 2000,
    max_applies: o[:max_applies],
    validate: o[:validate],
    fields: o[:fields] or ((s) -> s)
  }
end

@doc """
deps_of is the states a reducer's step sees from the reducers it runs after, leaving out any without a state.

    deps_of(reducer("c", stepped, {after: ["a", "b"]}), {"a" => 1}) #=> {"a" => 1}
"""
def deps_of(r, states)
  reduce(
    fn(acc, d)
      s = get(states, d)
      if s.nil?
        acc
      else
        assoc(acc, d, s)
      end
    end,
    {},
    r[:after]
  )
end

test "options_of fills each default and keeps live on unless enabled is false, and deps_of hands a step its dependencies' states"
  o = options_of(nil)
  assert o[:enabled] and
    o[:budget_ms] == 2000 and
    o[:max_applies].nil? and
    o[:validate].nil?
  assert o[:fields]({"x" => 1}) == {"x" => 1}
  assert options_of({enabled: true})[:enabled] == true
  assert options_of({enabled: false})[:enabled] == false
  assert options_of({budget_ms: 5, max_applies: [1, 100]})[:max_applies] ==
    [1, 100]
  r = reducer("c", stepped, {after: %w[a b]})
  assert deps_of(r, {"a" => 1, "b" => 2, "z" => 3}) == {"a" => 1, "b" => 2}
  assert deps_of(r, {}) == {}
end

@doc """
run_step: one reducer's step on an input, as a kyohi result: its own refusal, a raise as `panicked: …`, a step past the budget as `timed out: over Nms`.

    second(kyohi::refusal_of(run_step(reducer("a", (_i) -> raise(:boom, "probe panic")), nil, nil))) #=> "panicked: probe panic"
"""
def run_step(r, i, budget_ms)
  if budget_ms.nil?
    r[:step](i)
  else
    timeout(budget_ms, () -> r[:step](i))
  end
rescue :timeout
  refused(refusal(:timeout, "timed out: over #{to_s(budget_ms)}ms"))
rescue e
  refused(refusal(:panicked, "panicked: #{e.message}"))
end

test "run_step answers a step's result, its refusal, a raise as panicked and a step past its budget as timed out"
  i = input(1, {}, nil, {}, [])
  assert get(
    value(run_step(reducer("a", (j) -> stepped(j.generation)), i, nil)),
    :state
  ) == 1
  assert get(
    value(run_step(reducer("a", (j) -> stepped(j.generation)), i, 1000)),
    :state
  ) == 1
  no = run_step(reducer("a", (_j) -> refused(refusal(:no, "not this"))), i, nil)
  assert not ok?(no) and second(kyohi::refusal_of(no)) == "not this"
  boom = run_step(reducer("a", (_j) -> raise(:boom, "bang")), i, nil)
  assert second(kyohi::refusal_of(boom)) == "panicked: bang"
  slow = run_step(
    reducer(
      "a",
      fn(_j)
        sleep_for(200)
        stepped(1)
      end
    ),
    i,
    10
  )
  assert second(kyohi::refusal_of(slow)) == "timed out: over 10ms"
end

@doc """
register: a machine over an initial snapshot: the reducers ordered by order_of, each run once at generation 0 unless the options turn live off. A reducer that refuses the initial snapshot raises :initial, and an initial snapshot the validator refuses raises :invalid.

    live_generation(register([], [], {"x" => "1"})) #=> 0
"""
def register(schema, reducers, initial, opts?)
  o = options_of(opts)
  ordered = order_of(reducers)
  if o[:validate] != nil
    bad = o[:validate](initial)
    if bad != nil
      raise(:invalid, "the initial config is invalid: #{bad}")
    end
  end
  fields = o[:fields](initial)
  everything = map(first, map_entries(fields))
  states = if o[:enabled]
    reduce(
      fn(acc, r)
        res = run_step(
          r,
          input(0, initial, nil, deps_of(r, acc), everything),
          nil
        )
        if not ok?(res)
          raise(
            :initial,
            "reducer #{r[:name]} refused the initial config: #{second(kyohi::refusal_of(res))}",
            {data: {names: [r[:name]]}}
          )
        end
        assoc(acc, r[:name], value(res)[:state])
      end,
      {},
      ordered
    )
  else
    {}
  end
  machine(
    schema,
    ordered,
    o,
    view(0, initial, states, "initial"),
    fields,
    [],
    [],
    cell(false)
  )
end

test "register steps each reducer once at generation 0 when enabled and none when disabled, and refuses an initial snapshot a reducer or the validator refuses"
  rs = [
    reducer("b", (i) -> stepped(i.deps), {after: ["a"]}),
    reducer("a", (i) -> stepped(i.generation))
  ]
  on = register([], rs, {"x" => "1"}, {enabled: true})
  assert order(on) == %w[a b] and live_generation(on) == 0
  assert states_of(on) == {"a" => 0, "b" => {"a" => 0}}
  assert log_of(on) == [] and on.current.cause == "initial"
  off = register([], rs, {"x" => "1"}, {enabled: false})
  assert states_of(off) == {} and order(off) == %w[a b]
  picky = [reducer("a", (_i) -> refused(refusal(:no, "never")))]
  assert raises?(:initial, () -> register([], picky, {}))
  assert caught(() -> register([], picky, {})).data == {names: ["a"]}
  assert raises?(
    :invalid,
    () -> register([], [], {}, {validate: (_s) -> "empty"})
  )
  assert live_generation(register([], [], {}, {validate: (_s) -> nil})) == 0
end

@doc """
live_generation: the number of a machine's live generation.

    live_generation(register([], [], {})) #=> 0
"""
def live_generation(m)
  m.current.n
end

@doc """
order: the names of a machine's reducers in run order.

    order(register([], [reducer("b", stepped), reducer("a", stepped)], {})) #=> ["a", "b"]
"""
def order(m)
  map((r) -> r[:name], m.reducers)
end

@doc """
states_of: the state of each reducer in the live generation, by name.

    states_of(register([], [reducer("a", (_i) -> stepped(1))], {})) #=> {"a" => 1}
"""
def states_of(m)
  m.current.states
end

@doc """
log_of: every record a machine has logged, oldest first.

    log_of(register([], [], {})) #=> []
"""
def log_of(m)
  m.log
end

@doc """
outcome_kind: the outcome's kind as text: committed, dry_run, unchanged or refused.

    outcome_kind(unchanged(0)) #=> "unchanged"
"""
def outcome_kind(o)
  case o
  when committed(_)
    "committed"
  when dry_run(_)
    "dry_run"
  when unchanged(_)
    "unchanged"
  when refused_at(_, _, _, _)
    "refused"
  end
end

@doc """
generation_of: the generation an outcome names: the plan's, the live one when unchanged, the one refused.

    generation_of(unchanged(4)) #=> 4
"""
def generation_of(o)
  case o
  when committed(p)
    p.generation
  when dry_run(p)
    p.generation
  when unchanged(g)
    g
  when refused_at(g, _, _, _)
    g
  end
end

@doc """
plan_of: the plan of a committed or dry-run outcome, nil for any other.

    plan_of(unchanged(0)) #=> nil
"""
def plan_of(o)
  case o
  when committed(p)
    p
  when dry_run(p)
    p
  when unchanged(_)
    nil
  when refused_at(_, _, _, _)
    nil
  end
end

@doc """
shown is a field value as the log diff shows it: redacted when the path is secret, as is otherwise.

    shown([rule("auth.token", :hot, {secret: true})], "auth.token", "k") #=> "<redacted>"
    shown([], "x", "1") #=> "1"
"""
def shown(schema, path, v)
  if v != nil and secret?(schema, path)
    REDACTED
  else
    v
  end
end

test "shown redacts a secret path's value and keeps nil and every other value"
  schema = [rule("auth", :hot, {secret: true})]
  assert shown(schema, "auth.token", "k") == REDACTED
  assert shown(schema, "auth.token", nil).nil?
  assert shown(schema, "ui", "dark") == "dark"
end

@doc """
changes_of: what moved between the applied fields and a candidate's: the paths that changed, the log diff with each secret redacted, and the fields to apply, where a banded field that moved inside its band keeps its applied value.

    changes_of([], {"x" => 1}, {"x" => 2})[:changed] #=> ["x"]
"""
def changes_of(schema, old, new)
  paths = map(first, map_entries({**old, **new}))
  reduce(
    fn(acc, p)
      a = get(old, p)
      b = get(new, p)
      if a == b
        acc
      elsif a != nil and b != nil and within_band?(schema, p, a, b)
        assoc(acc, :applied, assoc(acc[:applied], p, a))
      else
        assoc(
          assoc(acc, :changed, append(acc[:changed], [p])),
          :diff,
          append(
            acc[:diff],
            [change(p, shown(schema, p, a), shown(schema, p, b))]
          )
        )
      end
    end,
    {changed: [], diff: [], applied: new},
    paths
  )
end

@doc """
due? is whether a reducer runs in a transaction: it reads every field, a field under its reads changed, or a reducer it runs after ran.

    due?(reducer("a", stepped, {reads: ["ui"]}), ["net.port"], []) #=> false
    due?(reducer("a", stepped, {reads: ["ui"]}), ["ui.theme"], []) #=> true
"""
def due?(r, changed, moved)
  is_empty(r[:reads]) or
    any?((c) -> any?((p) -> under?(c, p), r[:reads]), changed) or
    any?((d) -> member?(d, moved), r[:after])
end

@doc """
prepared_steps runs every due reducer of an enabled machine in order on a candidate: the new states, the names that ran and their keyed effects, or the first refusal as failed.

    prepared_steps(register([], [reducer("a", (i) -> stepped(i.generation))], {}), {"x" => "1"}, 1, ["x"])[:ran] #=> ["a"]
"""
def prepared_steps(m, candidate, next, changed)
  reduce(
    fn(acc, r)
      if acc[:failed] != nil or not due?(r, changed, acc[:ran])
        acc
      else
        i = input(
          next,
          candidate,
          get(m.current.states, r[:name]),
          deps_of(r, acc[:states]),
          changed
        )
        res = run_step(r, i, m.options[:budget_ms])
        if ok?(res)
          out = value(res)
          fx = map(
            (p) -> keyed(next, r[:name], p[0], p[1]),
            enumerate(out[:effects])
          )
          {
            states: assoc(acc[:states], r[:name], out[:state]),
            ran: append(acc[:ran], [r[:name]]),
            effects: append(acc[:effects], fx),
            failed: nil
          }
        else
          assoc(acc, :failed, [r[:name], second(kyohi::refusal_of(res))])
        end
      end
    end,
    {states: m.current.states, ran: [], effects: [], failed: nil},
    if m.options[:enabled]
      m.reducers
    else
      []
    end
  )
end

test "changes_of finds each moved path, redacts a secret in the diff and keeps a banded value moved inside its band"
  schema = [rule("gain", :hot, {band: 0.5}), rule("auth", :hot, {secret: true})]
  c = changes_of(
    schema,
    {"gain" => "1.0", "auth.k" => "a", "x" => "1", "gone" => "1"},
    {"gain" => "1.2", "auth.k" => "b", "x" => "1", "new" => "2"}
  )
  assert sort_keyed((p) -> p, c[:changed]) == %w[auth.k gone new]
  assert c[:applied]["gain"] == "1.0"
  hidden = find(c[:diff], (d) -> d.path == "auth.k")
  assert hidden.from == REDACTED and hidden.to == REDACTED
  assert changes_of([], {"x" => 1}, {"x" => 1})[:changed] == []
end

test "a reducer is due when it reads every field, a field under its reads moved, or one it runs after ran, and prepared_steps runs only due reducers of an enabled machine"
  ui = reducer(
    "ui",
    (i) -> stepped(i.generation, [intent("paint", "x")]),
    {reads: ["ui"]}
  )
  after = reducer(
    "after",
    (i) -> stepped(i.deps),
    {after: ["ui"], reads: ["none"]}
  )
  all = reducer("all", (i) -> stepped(i.changed))
  assert due?(all, [], []) and due?(ui, ["ui.theme"], [])
  assert not due?(ui, ["net.port"], []) and due?(after, ["net.port"], ["ui"])
  on = register([], [ui, after, all], {}, {enabled: true})
  steps = prepared_steps(on, {"ui.theme" => "dark"}, 1, ["ui.theme"])
  assert steps[:ran] == %w[all ui after] and steps[:failed].nil?
  assert map(keyed_text, steps[:effects]) == ["1/ui/0:intent:paint:x"]
  assert steps[:states]["after"] == {"ui" => 1}
  quiet = prepared_steps(on, {"net.port" => "1"}, 1, ["net.port"])
  assert quiet[:ran] == ["all"]
  off = register([], [ui, after, all], {}, {enabled: false})
  assert prepared_steps(off, {"ui.theme" => "dark"}, 1, ["ui.theme"])[:ran] ==
    []
  no = register(
    [],
    [
      reducer(
        "n",
        fn(i)
          if i.generation > 0
            refused(refusal(:no, "nope"))
          else
            stepped(0)
          end
        end
      )
    ],
    {}
  )
  assert prepared_steps(no, {"x" => "1"}, 1, ["x"])[:failed] == %w[n nope]
end

@doc """
machine_effects: the machine's own effects for the changed fields: one rebind or restart per component, one process effect naming every process field, sorted rebind, restart, process, then by text.

    map(effect_text, machine_effects([rule("p", :restart)], ["p.a", "p.b"])) #=> ["restart:p"]
"""
def machine_effects(schema, changed)
  per_field = flat_map(
    changed,
    fn(p)
      c = class_of(schema, p)
      if c == :rebind
        [rebind(component_of(schema, p))]
      elsif c == :restart
        [restart(component_of(schema, p))]
      else
        []
      end
    end
  )
  slow = filter((p) -> class_of(schema, p) == :process, changed)
  all = if is_empty(slow)
    per_field
  else
    append(per_field, [process(join(slow, ","))])
  end
  sort_keyed((e) -> "#{to_s(effect_rank(e))}:#{effect_text(e)}", distinct(all))
end

test "machine_effects asks one rebind or restart per component and one process effect for every process field, in rank order"
  schema = [
    rule("net", :rebind),
    rule("pool", :restart),
    rule("kernel", :process)
  ]
  fx = machine_effects(
    schema,
    %w[kernel.a pool.size net.port net.host kernel.b ui]
  )
  assert map(effect_text, fx) ==
    ["rebind:net", "restart:pool", "process:kernel.a,kernel.b"]
  assert machine_effects(schema, ["ui.theme"]) == []
end

@doc """
prepare: a candidate's plan against the live generation, or nil when nothing moved, or {failed: [reducer, reason]} when a due reducer refused.

    prepare(register([], [], {"x" => "1"}), {"x" => "1"}, 1) #=> nil
    prepare(register([], [], {"x" => "1"}), {"x" => "2"}, 1)[:plan].changed #=> ["x"]
"""
def prepare(m, candidate, next)
  moved = changes_of(m.schema, m.applied, m.options[:fields](candidate))
  if is_empty(moved[:changed])
    nil
  else
    steps = prepared_steps(m, candidate, next, moved[:changed])
    if steps[:failed] != nil
      {failed: steps[:failed], diff: moved[:diff]}
    else
      cost = reduce(
        fn(top, p)
          c = class_of(m.schema, p)
          if rank(c) > rank(top)
            c
          else
            top
          end
        end,
        :hot,
        moved[:changed]
      )
      ours = map(
        (p) -> keyed(next, "machine", p[0], p[1]),
        enumerate(machine_effects(m.schema, moved[:changed]))
      )
      {
        failed: nil,
        diff: moved[:diff],
        applied: moved[:applied],
        states: steps[:states],
        plan: plan(
          next,
          moved[:changed],
          cost,
          steps[:ran],
          append(ours, steps[:effects])
        )
      }
    end
  end
end

@doc """
logged is a machine with an entry appended to its log when keep holds, else the machine as it was.

    size(log_of(logged(register([], [], {}), true, entry(1, "t", 0, [], unchanged(0))))) #=> 1
"""
def logged(m, keep, e)
  if keep
    machine(**m, log: append(m.log, [e]))
  else
    m
  end
end

@doc """
refuse is a refused transaction: the outcome refused_at the next generation, logged when keep holds, the live generation left as it was.

    generation_of(refuse(register([], [], {}), 0, "t", true, :rate, nil, "busy", [])[:outcome]) #=> 1
"""
def refuse(m, at, cause, keep, stage, subscriber, reason, diff)
  next = live_generation(m) + 1
  o = refused_at(next, stage, subscriber, reason)
  {machine: logged(m, keep, entry(next, cause, at, diff, o)), outcome: o}
end

@doc """
recent is the apply times inside the rate window before a node time.

    recent([0, 50, 90], 100, 60) #=> [50, 90]
"""
def recent(applies, at, window)
  filter((t) -> at - t < window, applies)
end

@doc """
transact is one transaction with no reentry guard: validate, prepare, then a dry run, a rate refusal or the commit.

    outcome_kind(transact(register([], [], {"x" => "1"}), {"x" => "2"}, "t", 0, false)[:outcome]) #=> "committed"
"""
def transact(m, candidate, cause, at, dry)
  next = live_generation(m) + 1
  keep = not dry
  bad = if m.options[:validate].nil?
    nil
  else
    m.options[:validate](candidate)
  end
  if bad != nil
    refuse(m, at, cause, keep, :validate, nil, bad, [])
  else
    p = prepare(m, candidate, next)
    limit = m.options[:max_applies]
    if p.nil?
      {machine: m, outcome: unchanged(live_generation(m))}
    elsif p[:failed] != nil
      refuse(
        m,
        at,
        cause,
        keep,
        :prepare,
        p[:failed][0],
        p[:failed][1],
        p[:diff]
      )
    elsif dry
      {machine: m, outcome: dry_run(p[:plan])}
    elsif limit != nil and size(recent(m.applies, at, limit[1])) >= limit[0]
      refuse(
        m,
        at,
        cause,
        true,
        :rate,
        nil,
        "more than #{to_s(limit[0])} applies in #{to_s(limit[1])}ms",
        p[:diff]
      )
    else
      o = committed(p[:plan])
      done = machine(
        **m,
        current: view(next, candidate, p[:states], cause),
        applied: p[:applied],
        applies: if limit.nil?
          m.applies
        else
          append(recent(m.applies, at, limit[1]), [at])
        end
      )
      {
        machine: logged(done, true, entry(next, cause, at, p[:diff], o)),
        outcome: o
      }
    end
  end
end

test "prepare plans the costliest class with the machine's effects first, answers nil when nothing moved, and names the reducer that refused"
  schema = [rule("pool", :restart)]
  r = reducer("a", (i) -> stepped(i.generation, [intent("note", "x")]))
  m = register(schema, [r], {"pool.size" => "1", "ui" => "a"})
  p = prepare(m, {"pool.size" => "2", "ui" => "b"}, 1)
  assert p[:plan].class == :restart and p[:plan].ran == ["a"]
  assert map(keyed_text, p[:plan].effects) ==
    %w[1/machine/0:restart:pool 1/a/0:intent:note:x]
  assert prepare(m, {"pool.size" => "1", "ui" => "a"}, 1).nil?
  bad = register(
    [],
    [
      reducer(
        "n",
        fn(i)
          if i.generation > 0
            refused(refusal(:no, "nope"))
          else
            stepped(0)
          end
        end
      )
    ],
    {"x" => "1"}
  )
  failed = prepare(bad, {"x" => "2"}, 1)
  assert failed[:failed] == %w[n nope] and size(failed[:diff]) == 1
end

test "a transaction logs what it keeps, refuses a validator's no and a rate past its limit, and commits or dry-runs the rest"
  m = register([], [], {"x" => "1"}, {max_applies: [1, 1000]})
  e = entry(1, "t", 0, [], unchanged(0))
  assert log_of(logged(m, false, e)) == [] and log_of(logged(m, true, e)) == [e]
  r = refuse(m, 5, "op", false, :validate, nil, "bad", [])
  assert r[:outcome] == refused_at(1, :validate, nil, "bad") and
    log_of(r[:machine]) == []
  assert size(
    log_of(refuse(m, 5, "op", true, :rate, nil, "slow", [])[:machine])
  ) == 1
  assert recent([0, 500, 900], 1000, 600) == [500, 900] and
    recent([], 1, 1) == []
  one = transact(m, {"x" => "2"}, "op", 10, false)
  assert outcome_kind(one[:outcome]) == "committed" and
    one[:machine].applies == [10]
  two = transact(one[:machine], {"x" => "3"}, "op", 20, false)
  assert two[:outcome].stage == :rate and live_generation(two[:machine]) == 1
  later = transact(one[:machine], {"x" => "3"}, "op", 2000, false)
  assert outcome_kind(later[:outcome]) == "committed"
  dry = transact(m, {"x" => "2"}, "op", 10, true)
  assert outcome_kind(dry[:outcome]) == "dry_run" and
    live_generation(dry[:machine]) == 0
  assert transact(m, {"x" => "1"}, "op", 10, false)[:outcome] == unchanged(0)
  picky = register(
    [],
    [],
    {"x" => "1"},
    {
      validate: fn(s)
        if s["x"] == "bad"
          "no bad"
        end
      end
    }
  )
  v = transact(picky, {"x" => "bad"}, "op", 0, false)
  assert v[:outcome].stage == :validate and v[:outcome].reason == "no bad"
  assert size(log_of(v[:machine])) == 1
end

@doc """
held_transaction: a transaction run with the machine marked busy, so a submit from inside a step is refused as reentrant rather than queued.

    outcome_kind(held_transaction(register([], [], {"x" => "1"}), {"x" => "2"}, "t", 0, true)[:outcome]) #=> "dry_run"
"""
def held_transaction(m, candidate, cause, at, dry)
  busy = m.busy
  if cell_get(busy)
    {
      machine: m,
      outcome: refused_at(
        live_generation(m) + 1,
        :reentrant,
        nil,
        "a reducer may not submit config during a transaction"
      )
    }
  else
    cell_put(busy, true)
    begin
      transact(m, candidate, cause, at, dry)
    ensure
      cell_put(busy, false)
    end
  end
end

test "held_transaction refuses a submit from inside a step as reentrant, and frees the machine after"
  m = register([], [], {"x" => "1"})
  cell_put(m.busy, true)
  o = held_transaction(m, {"x" => "2"}, "op", 0, false)[:outcome]
  assert o.stage == :reentrant and generation_of(o) == 1
  cell_put(m.busy, false)
  t = held_transaction(m, {"x" => "2"}, "op", 0, false)
  assert outcome_kind(t[:outcome]) == "committed" and
    not cell_get(t[:machine].busy)
end

@doc """
submit: one transaction of a candidate snapshot: {machine:, outcome:}, the machine unchanged unless the outcome is committed (a refusal is logged). opts: cause (who submitted) and at (the node time in ms, for the rate limit).

    outcome_kind(submit(register([], [], {"x" => "1"}), {"x" => "2"})[:outcome]) #=> "committed"
"""
def submit(m, candidate, opts?)
  o = opts or {}
  held_transaction(
    m,
    candidate,
    o[:cause] or "submit",
    if o[:at].nil?
      node_time
    else
      o[:at]
    end,
    false
  )
end

@doc """
dry_run_of: the plan a submit of the candidate would apply, as a dry_run outcome, changing nothing.

    outcome_kind(dry_run_of(register([], [], {"x" => "1"}), {"x" => "2"})) #=> "dry_run"
"""
def dry_run_of(m, candidate)
  held_transaction(m, candidate, "dry-run", 0, true)[:outcome]
end

test "submit commits with its cause and time and dry_run_of plans without changing the machine"
  m = register([], [], {"x" => "1"})
  t = submit(m, {"x" => "2"}, {cause: "op", at: 7})
  assert live_generation(t[:machine]) == 1 and t[:machine].current.cause == "op"
  assert retsu::last(log_of(t[:machine])).at == 7
  assert submit(m, {"x" => "2"})[:machine].current.cause == "submit"
  d = dry_run_of(m, {"x" => "2"})
  assert outcome_kind(d) == "dry_run" and
    plan_of(d).changed == ["x"] and
    live_generation(m) == 0
end

@doc """
runner: an effects outbox that runs each keyed effect once and quarantines a subscriber whose effects fail threshold times in a row.

    runner(3).threshold #=> 3
"""
def runner(threshold)
  outbox(blue::max(threshold, 1), [], {}, {}, {})
end

@doc """
enqueue: an outbox holding the keyed effects it has not run or held yet.

    size(enqueue(runner(1), [keyed(1, "a", 0, rebind("x"))]).pending) #=> 1
"""
def enqueue(box, effects)
  reduce(
    fn(b, e)
      k = key_text(e)
      if get(b.done, k) != nil or any?((p) -> key_text(p) == k, b.pending)
        b
      else
        outbox(**b, pending: append(b.pending, [e]))
      end
    end,
    box,
    effects
  )
end

@doc """
release: an outbox that runs a quarantined subscriber's effects again.

    release(outbox(1, [], {}, {"a" => 1}, {"a" => 1}), "a").quarantined #=> {}
"""
def release(box, subscriber)
  outbox(
    **box,
    quarantined: dissoc(box.quarantined, subscriber),
    failures: dissoc(box.failures, subscriber)
  )
end

@doc """
tried applies one effect and answers nil when it took, else the reason: a refusal's why or the raise as panicked.

    tried((_e) -> nil, keyed(1, "a", 0, rebind("x"))) #=> nil
    tried((_e) -> refused(refusal(:busy, "not now")), keyed(1, "a", 0, rebind("x"))) #=> "not now"
"""
def tried(apply, e)
  res = apply(e)
  if kyohi::result?(res) and not ok?(res)
    second(kyohi::refusal_of(res))
  end
rescue err
  "panicked: #{err.message}"
end

test "tried answers nil for an effect that took, the refusal's why, and a raise as panicked"
  k = keyed(1, "a", 0, rebind("x"))
  assert tried((_e) -> nil, k).nil? and tried((_e) -> ok(1), k).nil?
  assert tried((_e) -> refused(refusal(:busy, "not now")), k) == "not now"
  assert tried((_e) -> raise(:down, "gone"), k) == "panicked: gone"
end

@doc """
drain: each pending effect applied in order: {outbox:, report:}. enqueue never holds an effect already run, so each key runs once; a quarantined subscriber's effect is held, a failure stays pending and counts toward its subscriber's breaker, and the rest proceed.

    drain(enqueue(runner(1), [keyed(1, "a", 0, rebind("x"))]), (_e) -> nil)[:report][:applied] #=> ["1/a/0"]
"""
def drain(box, apply)
  start = {
    box: outbox(**box, pending: []),
    report: {applied: [], skipped: [], failed: [], quarantined: []}
  }
  out = reduce(
    fn(acc, e)
      b = acc[:box]
      r = acc[:report]
      k = key_text(e)
      sub = e.subscriber
      if get(b.quarantined, sub) != nil
        {
          box: outbox(**b, pending: append(b.pending, [e])),
          report: assoc(r, :skipped, append(r[:skipped], [k]))
        }
      else
        bad = tried(apply, e)
        if bad.nil?
          {
            box: outbox(
              **b,
              done: assoc(b.done, k, true),
              failures: dissoc(b.failures, sub)
            ),
            report: assoc(r, :applied, append(r[:applied], [k]))
          }
        else
          n = (get(b.failures, sub) or 0) + 1
          tripped = n >= b.threshold
          {
            box: outbox(
              **b,
              pending: append(b.pending, [e]),
              failures: assoc(b.failures, sub, n),
              quarantined: if tripped
                assoc(b.quarantined, sub, e.generation)
              else
                b.quarantined
              end
            ),
            report: assoc(
              assoc(r, :failed, append(r[:failed], [[k, bad]])),
              :quarantined,
              if tripped
                append(r[:quarantined], [[sub, e.generation]])
              else
                r[:quarantined]
              end
            )
          }
        end
      end
    end,
    start,
    box.pending
  )
  {outbox: out[:box], report: out[:report]}
end

@doc """
selector: a memoized view over a generation: f runs again only when a field under its reads moved.

    selector(["ui"], (g) -> g.n).last #=> nil
"""
def selector(reads, f)
  memo(reads, f, nil)
end

@doc """
selected: a selector's value for a generation's view: {selector:, value:, fresh:}, fresh false when its slice is as it was and the old value is kept by identity.

    selected(selector(["ui"], (g) -> g.snapshot["ui.theme"]), view(1, {"ui.theme" => "dark"}, {}, "t"))[:value] #=> "dark"
"""
def selected(sel, g, fields?)
  flat = (fields or ((s) -> s))(g.snapshot)
  slice = filter(
    (e) -> is_empty(sel.reads) or any?((p) -> under?(first(e), p), sel.reads),
    map_entries(flat)
  )
  if sel.last != nil and sel.last[0] == slice
    {selector: sel, value: sel.last[1], fresh: false}
  else
    v = (sel.f)(g)
    {selector: memo(**sel, last: [slice, v]), value: v, fresh: true}
  end
end

test "selected reads its slice through the machine's fields when given, and the snapshot as its own fields when not"
  sel = selector(["ui"], (g) -> g.n)
  nested = view(1, {"ui" => {"theme" => "dark"}}, {}, "t")
  flat = (snap) -> {"ui.theme" => snap["ui"]["theme"]}
  given = selected(sel, nested, flat)
  assert given[:fresh] and
    given[:value] == 1 and
    given[:selector].last[0] == [%w[ui.theme dark]]
  again = selected(
    given[:selector],
    view(2, {"ui" => {"theme" => "dark"}}, {}, "t"),
    flat
  )
  assert not again[:fresh] and again[:value] == 1
  absent = selected(sel, view(3, {"ui.theme" => "dark", "x" => "1"}, {}, "t"))
  assert absent[:value] == 3 and
    absent[:selector].last[0] == [%w[ui.theme dark]]
end

@doc """
VECTORS_SHA256 is the sha256 of the shared live vector file, the one the Rust suite reads.

    size(VECTORS_SHA256) #=> 64
"""
VECTORS_SHA256 = "652a2217c809841f4937946e5c6a04067d3207669cc814dc5efcb90299ffb3f6"

@doc """
vectors_text is the shared live conformance vector file's text.

    digest_hex("sha256", vectors_text) == VECTORS_SHA256 #=> true
"""
def vectors_text()
  fixture("settei/live", "vectors.json")
end

@doc """
hits? is whether a vector's trigger map names a field the snapshot holds at that value; no trigger never hits.

    hits?({"x" => "1"}, {"x" => "1", "y" => "2"}) #=> true
    hits?(nil, {"x" => "1"}) #=> false
"""
def hits?(want, snapshot)
  want != nil and
    any?((e) -> get(snapshot, first(e)) == e[1], map_entries(want))
end

@doc """
probe_text is a probe reducer's state as the vectors spell it.

    probe_text({g: 1, slice: "x=1", deps: "-", re: "-"}) #=> "g=1;slice=x=1;deps=-;re=-"
"""
def probe_text(p)
  "g=#{to_s(p[:g])};slice=#{p[:slice]};deps=#{p[:deps]};re=#{p[:re]}"
end

@doc """
probe_reentry is what a probe saw when its vector asks it to submit from inside a step: the refusal stage, or - when it did not or was not refused.

    probe_reentry({}, cell(nil), {}) #=> "-"
"""
def probe_reentry(spec, handle, snapshot)
  m = cell_get(handle)
  if m != nil and hits?(spec["reenter_on"], snapshot)
    o = submit(m, snapshot, {cause: "reenter"})[:outcome]
    if outcome_kind(o) == "refused"
      "refused:#{to_s(o.stage)}"
    else
      "-"
    end
  else
    "-"
  end
end

@doc """
probe_state is a probe reducer's step: it records the generation, the slice it reads, its deps and any reentry, sleeps past its budget on slow_on, and emits the intents its vector names.

    value(probe_state({"reads" => ["x"]}, cell(nil), input(2, {"x" => "1", "y" => "2"}, nil, {}, ["x"])))[:state][:slice] #=> "x=1"
"""
def probe_state(spec, handle, i)
  snap = i.snapshot
  reads = spec["reads"] or []
  if hits?(spec["slow_on"], snap)
    sleep_for(spec["budget"] * 4)
  end
  re = probe_reentry(spec, handle, snap)
  slice = map(
    (e) -> "#{first(e)}=#{to_s(e[1])}",
    filter(
      (e) -> is_empty(reads) or any?((p) -> under?(first(e), p), reads),
      map_entries(snap)
    )
  )
  deps = sort_keyed(
    (t) -> t,
    map(
      (d) -> "#{d}@#{to_s(get(i.deps, d)[:g])}",
      filter((d) -> get(i.deps, d) != nil, spec["after"] or [])
    )
  )
  stepped(
    {
      g: i.generation,
      slice: join(slice, ","),
      deps: if is_empty(deps)
        "-"
      else
        join(deps, ",")
      end,
      re:
    },
    map(
      (e) -> intent(e["kind"], get(snap, e["from"]) or ""),
      spec["emit"] or []
    )
  )
end

@doc """
probe is the reducer a vector describes: it refuses on fail_on, raises :probe on panic_on, and otherwise steps as probe_state.

    probe({"name" => "p"}, cell(nil))[:name] #=> "p"
"""
def probe(spec, handle)
  reducer(
    spec["name"],
    fn(i)
      if hits?(spec["fail_on"], i.snapshot)
        refused(refusal(:fail, "fail: probe refused"))
      elsif hits?(spec["panic_on"], i.snapshot)
        raise(:probe, "probe panic")
      else
        probe_state(spec, handle, i)
      end
    end,
    {after: spec["after"] or [], reads: spec["reads"] or []}
  )
end

@doc """
vector_schema is a vector's schema rows as rules.

    vector_schema({"schema" => [{"prefix" => "net", "class" => "rebind"}]})[0][:class] #=> :rebind
"""
def vector_schema(c)
  map(
    fn(r)
      rule(
        r["prefix"],
        class_named(r["class"]),
        {component: r["component"], secret: r["secret"], band: r["hysteresis"]}
      )
    end,
    c["schema"]
  )
end

@doc """
vector_options is a vector's options as a machine's: enabled, budget, rate limit and a validator refusing the snapshots validate_refuse hits.

    vector_options({})[:budget_ms] #=> 2000
"""
def vector_options(c)
  o = c["options"] or {}
  refuse = o["validate_refuse"]
  {
    enabled: o["enabled"] != false,
    budget_ms: o["prepare_budget_ms"] or 2000,
    max_applies: o["max_applies"],
    validate: if refuse.nil?
      nil
    else
      fn(s)
        if hits?(refuse, s)
          "invalid"
        end
      end
    end
  }
end

@doc """
registered is the machine a vector registers: its schema, its probe reducers and its initial snapshot.

    order(registered({"schema" => [], "reducers" => [{"name" => "b"}, {"name" => "a"}], "initial" => {}}, cell(nil))) #=> ["a", "b"]
"""
def registered(c, handle)
  opts = vector_options(c)
  register(
    vector_schema(c),
    map(
      (r) -> probe(assoc(r, "budget", opts[:budget_ms]), handle),
      c["reducers"]
    ),
    c["initial"],
    opts
  )
end

test "a vector's probe reducer records what it saw, refuses, raises :probe, and is refused when it reenters"
  assert hits?({"x" => "1"}, {"x" => "1"}) and
    not hits?({"x" => "2"}, {"x" => "1"}) and
    not hits?(nil, {})
  assert probe_text({g: 2, slice: "a=1", deps: "b@1", re: "-"}) ==
    "g=2;slice=a=1;deps=b@1;re=-"
  handle = cell(nil)
  assert probe_reentry({"reenter_on" => {"x" => "1"}}, handle, {"x" => "1"}) ==
    "-"
  m = register([], [], {"x" => "1"})
  cell_put(handle, m)
  cell_put(m.busy, true)
  assert probe_reentry({"reenter_on" => {"x" => "2"}}, handle, {"x" => "2"}) ==
    "refused:reentrant"
  assert probe_reentry({"reenter_on" => {"x" => "2"}}, handle, {"x" => "3"}) ==
    "-"
  cell_put(m.busy, false)
  spec = {
    "name" => "p",
    "reads" => ["a"],
    "after" => ["q"],
    "emit" => [{"kind" => "note", "from" => "a"}]
  }
  st = value(
    probe_state(
      spec,
      cell(nil),
      input(3, {"a" => "1", "b" => "2"}, nil, {"q" => {g: 2}}, ["a"])
    )
  )
  assert probe_text(st[:state]) == "g=3;slice=a=1;deps=q@2;re=-"
  assert st[:effects] == [intent("note", "1")]
  p = probe(
    {
      "name" => "p",
      "fail_on" => {"x" => "f"},
      "panic_on" => {"x" => "p"},
      "after" => ["q"]
    },
    cell(nil)
  )
  assert p[:name] == "p" and p[:after] == ["q"] and p[:reads] == []
  assert raises?(:probe, () -> p[:step](input(1, {"x" => "p"}, nil, {}, [])))
  assert not ok?(p[:step](input(1, {"x" => "f"}, nil, {}, [])))
  assert ok?(p[:step](input(1, {"x" => "ok"}, nil, {}, [])))
end

test "a vector's schema, options and reducers register as the machine the Rust runner builds"
  c = {
    "schema" => [
      {
        "prefix" => "auth",
        "class" => "hot",
        "secret" => true,
        "hysteresis" => nil
      }
    ],
    "options" => {
      "enabled" => false,
      "prepare_budget_ms" => 50,
      "validate_refuse" => {"x" => "bad"}
    },
    "reducers" => [{"name" => "b", "after" => ["a"]}, {"name" => "a"}],
    "initial" => {"x" => "1"}
  }
  s = vector_schema(c)
  assert s[0][:prefix] == "auth" and s[0][:secret] == true
  o = vector_options(c)
  assert o[:enabled] == false and o[:budget_ms] == 50
  assert o[:validate]({"x" => "bad"}) == "invalid" and
    o[:validate]({"x" => "1"}).nil?
  assert vector_options({})[:enabled] and vector_options({})[:validate].nil?
  m = registered(c, cell(nil))
  assert order(m) == %w[a b] and states_of(m) == {}
  assert raises?(
    :bad_option,
    () -> vector_schema({"schema" => [{"prefix" => "a", "class" => "warm"}]})
  )
end

@doc """
mismatch names one expectation a conformance case missed: nothing when want equals got, else one problem line.

    mismatch("c1", "stage", "commit", "commit") #=> []
    mismatch("c1", "stage", "commit", "check") #=> ["c1: stage: want commit, got check"]
"""
def mismatch(tag, what, want, got)
  if want == got
    []
  else
    ["#{tag}: #{what}: want #{to_s(want)}, got #{to_s(got)}"]
  end
end

@doc """
refusal_problems is what a refused outcome misses of a step's expected stage, subscriber and reason prefix.

    refusal_problems("c", {"stage" => "rate"}, refused_at(1, :rate, nil, "busy")) #=> []
    refusal_problems("c", {"stage" => "prepare"}, refused_at(1, :rate, nil, "busy")) #=> ["c: stage: want prepare, got rate"]
"""
def refusal_problems(tag, e, o)
  if outcome_kind(o) != "refused"
    []
  else
    append(
      append(
        if e["stage"].nil?
          []
        else
          mismatch(tag, "stage", e["stage"], to_s(o.stage))
        end,
        if e["subscriber"].nil?
          []
        else
          mismatch(tag, "subscriber", e["subscriber"], o.subscriber)
        end
      ),
      if e["reason_prefix"].nil? or starts_with?(o.reason, e["reason_prefix"])
        []
      else
        ["#{tag}: reason #{o.reason} does not start with #{e["reason_prefix"]}"]
      end
    )
  end
end

@doc """
plan_problems is what an outcome's plan misses of a step's expected ran, changed, class and effects.

    plan_problems("c", {"class" => "hot"}, committed(plan(1, ["x"], :restart, [], []))) #=> ["c: class: want hot, got restart"]
"""
def plan_problems(tag, e, o)
  p = plan_of(o)
  if p.nil?
    []
  else
    flat_map(
      [
        ["ran", (q) -> q.ran],
        ["changed", (q) -> q.changed],
        ["class", (q) -> to_s(q.class)],
        ["effects", (q) -> map(keyed_text, q.effects)]
      ],
      fn(row)
        want = get(e, row[0])
        if want.nil?
          []
        else
          mismatch(tag, row[0], want, row[1](p))
        end
      end
    )
  end
end

@doc """
state_problems is what a machine's reducer states miss of a step's expected states.

    state_problems("c", {"states" => {}}, register([], [], {})) #=> []
"""
def state_problems(tag, e, m)
  want = e["states"]
  got = states_of(m)
  if want.nil?
    []
  elsif want == {}
    mismatch(tag, "states", {}, got)
  else
    flat_map(
      map_entries(want),
      fn(w)
        s = get(got, first(w))
        mismatch(
          tag,
          "state #{first(w)}",
          w[1],
          if s.nil?
            nil
          else
            probe_text(s)
          end
        )
      end
    )
  end
end

@doc """
log_problems is what the machine's last log record misses of a step's expected diff.

    m = submit(register([], [], {"x" => "1"}), {"x" => "2"})[:machine]
    log_problems("c", {"log_diff" => [["x", "1", "2"]]}, m) #=> []
"""
def log_problems(tag, e, m)
  want = e["log_diff"]
  if want.nil?
    []
  else
    last = retsu::last(log_of(m))
    mismatch(
      tag,
      "log diff",
      want,
      map((c) -> [c.path, to_s(c.from or ""), to_s(c.to or "")], last.diff)
    )
  end
end

@doc """
step_problems is every expectation of one vector step its outcome and machine miss.

    step_problems("c", {"outcome" => "unchanged"}, unchanged(0), register([], [], {})) #=> []
"""
def step_problems(tag, e, o, m)
  flat_map(
    [
      mismatch(tag, "outcome", e["outcome"], outcome_kind(o)),
      if e["generation"].nil?
        []
      else
        mismatch(tag, "generation", e["generation"], generation_of(o))
      end,
      refusal_problems(tag, e, o),
      plan_problems(tag, e, o),
      if e["live_generation"].nil?
        []
      else
        mismatch(
          tag,
          "live generation",
          e["live_generation"],
          live_generation(m)
        )
      end,
      state_problems(tag, e, m),
      log_problems(tag, e, m)
    ],
    (xs) -> xs
  )
end

@doc """
stepped_problems runs a vector's steps in order from a machine and answers every expectation they miss.

    stepped_problems({"name" => "c", "steps" => [{"submit" => {"x" => "2"}, "expect" => {"outcome" => "committed", "generation" => 1}}]}, cell(nil), register([], [], {"x" => "1"})) #=> []
"""
def stepped_problems(c, handle, m)
  out = reduce(
    fn(acc, pair)
      step = pair[1]
      tag = "#{c["name"]} step #{to_s(pair[0])}"
      cell_put(handle, acc[:machine])
      t = if step["dry_run"] == true
        {
          machine: acc[:machine],
          outcome: dry_run_of(acc[:machine], step["submit"])
        }
      else
        submit(
          acc[:machine],
          step["submit"],
          {cause: "vector", at: step["at_ms"] or 0}
        )
      end
      {
        machine: t[:machine],
        problems: append(
          acc[:problems],
          step_problems(tag, step["expect"], t[:outcome], t[:machine])
        )
      }
    end,
    {machine: m, problems: []},
    enumerate(c["steps"])
  )
  out[:problems]
end

test "each problem finder answers nothing when a step meets its expectation and names the field it missed"
  assert mismatch("t", "w", 1, 1) == [] and
    mismatch("t", "w", 1, 2) == ["t: w: want 1, got 2"]
  r = refused_at(2, :prepare, "a", "fail: probe refused")
  assert refusal_problems(
    "t",
    {"stage" => "prepare", "subscriber" => "a", "reason_prefix" => "fail"},
    r
  ) == []
  assert refusal_problems("t", {"subscriber" => "b"}, r) ==
    ["t: subscriber: want b, got a"]
  assert refusal_problems("t", {"reason_prefix" => "x"}, r) ==
    ["t: reason fail: probe refused does not start with x"]
  assert refusal_problems("t", {"stage" => "rate"}, unchanged(1)) == []
  p = committed(plan(1, ["x"], :hot, ["a"], [keyed(1, "a", 0, intent("k", 1))]))
  assert plan_problems(
    "t",
    {
      "ran" => ["a"],
      "changed" => ["x"],
      "class" => "hot",
      "effects" => ["1/a/0:intent:k:1"]
    },
    p
  ) == []
  assert plan_problems("t", {"ran" => []}, p) ==
    ["t: ran: want [], got [\"a\"]"]
  assert plan_problems("t", {"ran" => []}, unchanged(0)) == []
  m = register([], [probe({"name" => "a"}, cell(nil))], {"x" => "1"})
  assert state_problems("t", {}, m) == []
  assert state_problems(
    "t",
    {"states" => {"a" => "g=0;slice=x=1;deps=-;re=-"}},
    m
  ) == []
  assert state_problems("t", {"states" => {}}, m) != []
  assert state_problems("t", {"states" => {"z" => "g=0"}}, m) ==
    ["t: state z: want g=0, got "]
  done = submit(
    register([rule("k", :hot, {secret: true})], [], {"k" => "a"}),
    {"k" => "b"}
  )
  assert log_problems(
    "t",
    {"log_diff" => [["k", REDACTED, REDACTED]]},
    done[:machine]
  ) == []
  assert log_problems("t", {}, done[:machine]) == []
  assert step_problems(
    "t",
    {"outcome" => "committed", "generation" => 1, "live_generation" => 1},
    done[:outcome],
    done[:machine]
  ) == []
  assert step_problems(
    "t",
    {"outcome" => "unchanged", "live_generation" => 0},
    done[:outcome],
    done[:machine]
  ) ==
    [
      "t: outcome: want unchanged, got committed",
      "t: live generation: want 0, got 1"
    ]
  c = {
    "name" => "v",
    "steps" => [
      {
        "submit" => {"x" => "2"},
        "dry_run" => true,
        "expect" => {"outcome" => "dry_run", "live_generation" => 0}
      },
      {
        "submit" => {"x" => "2"},
        "at_ms" => 5,
        "expect" => {"outcome" => "committed", "live_generation" => 1}
      },
      {"submit" => {"x" => "2"}, "expect" => {"outcome" => "committed"}}
    ]
  }
  assert stepped_problems(c, cell(nil), register([], [], {"x" => "1"})) ==
    ["v step 2: outcome: want committed, got unchanged"]
end

@doc """
case_problems: every expectation of one conformance vector its run does not meet, each named by case and step; registration errors compared by kind and names.

    case_problems({"name" => "c", "schema" => [], "reducers" => [], "initial" => {"x" => "1"}, "steps" => []}) #=> []
"""
def case_problems(c)
  handle = cell(nil)
  name = c["name"]
  want = c["register_error"]
  begin
    m = registered(c, handle)
    if want != nil
      ["#{name}: registration must fail"]
    else
      append(
        if c["order"].nil?
          []
        else
          mismatch(name, "order", c["order"], order(m))
        end,
        stepped_problems(c, handle, m)
      )
    end
  rescue e
    if want.nil?
      ["#{name}: #{to_s(e.kind)}: #{e.message}"]
    else
      append(
        mismatch(name, "register kind", want["kind"], to_s(e.kind)),
        mismatch(name, "register names", want["names"], e.data[:names])
      )
    end
  end
end

test "case_problems registers a vector and checks its order and steps, and compares a registration error by kind and names"
  base = {"name" => "c", "schema" => [], "initial" => {}, "steps" => []}
  ok_case = {
    **base,
    "reducers" => [{"name" => "b"}, {"name" => "a"}],
    "order" => %w[a b]
  }
  assert case_problems(ok_case) == []
  assert case_problems({**ok_case, "order" => %w[b a]}) ==
    ["c: order: want [\"b\", \"a\"], got [\"a\", \"b\"]"]
  dup = {**base, "reducers" => [{"name" => "a"}, {"name" => "a"}]}
  assert case_problems(
    {**dup, "register_error" => {"kind" => "duplicate", "names" => ["a"]}}
  ) == []
  assert case_problems(
    {**dup, "register_error" => {"kind" => "cycle", "names" => ["a"]}}
  ) == ["c: register kind: want cycle, got duplicate"]
  assert case_problems(dup) == ["c: duplicate: reducer a is registered twice"]
  assert case_problems({**ok_case, "register_error" => {"kind" => "cycle"}}) ==
    ["c: registration must fail"]
end

test "the shared vector file is the one the Rust suite reads, byte for byte"
  assert digest_hex("sha256", vectors_text) == VECTORS_SHA256
end

test "every live conformance vector holds, every expectation the Rust runner checks", {
  kind: :contract
}
  doc = json_read(vectors_text)
  cases = doc["cases"]
  assert size(cases) >= 19
  bad = flat_map(cases, case_problems)
  if not is_empty(bad)
    write_stderr(unlines(bad))
  end
  assert bad == []
end

@doc """
effects_fixture is three keyed effects over two generations and two subscribers, for the outbox tests.

    map(key_text, effects_fixture) #=> ["1/a/0", "1/b/0", "2/a/0"]
"""
def effects_fixture()
  [
    keyed(1, "a", 0, intent("write", "1")),
    keyed(1, "b", 0, intent("write", "1")),
    keyed(2, "a", 0, intent("write", "2"))
  ]
end

test "the outbox runs each keyed effect once, and a subscriber failing threshold times is quarantined with its generation while the rest proceed"
  box = enqueue(runner(2), effects_fixture)
  assert size(box.pending) == 3
  assert size(enqueue(box, effects_fixture).pending) == 3
  failing = fn(e)
    if e.subscriber == "a"
      raise(:down, "a is down")
    end
  end
  one = drain(box, failing)
  assert one[:report][:applied] == ["1/b/0"]
  assert map(first, one[:report][:failed]) == %w[1/a/0 2/a/0]
  assert one[:report][:quarantined] == [["a", 2]]
  assert one[:outbox].quarantined == {"a" => 2}
  two = drain(one[:outbox], (_e) -> nil)
  assert two[:report][:applied] == []
  assert two[:report][:skipped] == %w[1/a/0 2/a/0]
  three = drain(release(two[:outbox], "a"), (_e) -> nil)
  assert three[:report][:applied] == %w[1/a/0 2/a/0]
  assert enqueue(three[:outbox], effects_fixture).pending == []
  assert drain(runner(1), (_e) -> nil)[:report][:applied] == []
  assert effect?(rebind("x")) and not effect?(unchanged(0))
  assert outcome?(unchanged(0)) and not outcome?(rebind("x"))
  refusing = drain(
    enqueue(runner(1), [keyed(3, "c", 0, rebind("x"))]),
    (_e) -> refused(refusal(:busy, "not now"))
  )
  assert refusing[:report][:failed] == [["3/c/0", "not now"]]
end

test "a selector computes again only when a field under its reads moved, and keeps its value otherwise"
  calls = cell(0)
  sel = selector(
    ["ui"],
    fn(g)
      cell_put(calls, cell_get(calls) + 1)
      g.snapshot["ui.theme"]
    end
  )
  first_view = selected(
    sel,
    view(1, {"ui.theme" => "dark", "x" => "1"}, {}, "t")
  )
  assert first_view[:fresh] and first_view[:value] == "dark"
  same = selected(
    first_view[:selector],
    view(2, {"ui.theme" => "dark", "x" => "2"}, {}, "t")
  )
  assert not same[:fresh] and cell_get(calls) == 1
  moved = selected(
    same[:selector],
    view(3, {"ui.theme" => "light", "x" => "2"}, {}, "t")
  )
  assert moved[:fresh] and moved[:value] == "light" and cell_get(calls) == 2
end
