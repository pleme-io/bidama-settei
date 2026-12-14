@moduledoc """
settei::live (生) — live configuration as one transaction over one versioned snapshot: the live-config reducer model (laws L1-L10), the same spec pleme-hotswap's `live` implements in Rust, held to one shared vector file.

A reducer is a pure step from its previous state and an `input` (generation, snapshot, prev, deps, changed) to `stepped(state, effects)`, or a kyohi refusal. `register` orders the reducers by their `after` lists (Kahn's algorithm, ties by name) and refuses a cycle, an unknown dependency or a duplicate. `submit` runs one transaction: it validates, prepares every due reducer (one whose `reads` saw a change, or that runs after one that ran), refuses the whole generation on any refusal, raise or step over its budget, and only then swaps the snapshot and every state together and appends a log record whose diff hides each secret. A refusal never consumes a generation number. The plan's class is the highest of hot < rebind < restart < process over the changed fields, and the machine's own effects (one rebind or restart per component, one process effect) come before each reducer's, every effect keyed by generation, subscriber and ordinal. `runner` drains effects once per key with a breaker per subscriber; `selector` memoizes a view over its slice. This level holds the machine over flat fields and knows nothing of settei's models; settei's `start` and `tick` are a blue program's door to it.

    keyed_text(keyed(1, "a", 0, intent("write", "2"))) #=> "1/a/0:intent:write:2"
"""

use("fairu", [:fixture])
use("kyohi", %i[ok ok? refusal refused value])
use("retsu", %i[enumerate first flat_map is_empty size])

union effect =
  rebind(component)
  | restart(component)
  | process(reason)
  | intent(kind, payload)

record keyed(generation, subscriber, ordinal, effect)

record plan(generation, changed, class, ran, effects)

union outcome =
  committed(plan)
  | dry_run(plan)
  | unchanged(generation)
  | refused_at(generation, stage, subscriber, reason)

record change(path, from, to)

record entry(generation, cause, at, diff, outcome)

record input(generation, snapshot, prev, deps, changed)

record view(n, snapshot, states, cause)

record machine(schema, reducers, options, current, applied, log, applies, busy)

record outbox(threshold, pending, done, failures, quarantined)

record memo(reads, f, last)

REDACTED = "<redacted>"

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

def keyed_text(k)
  "#{key_text(k)}:#{effect_text(k.effect)}"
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

@doc """
live_generation: the number of a machine's live generation.
"""
def live_generation(m)
  m.current.n
end

@doc """
order: the names of a machine's reducers in run order.
"""
def order(m)
  map((r) -> r[:name], m.reducers)
end

@doc """
states_of: the state of each reducer in the live generation, by name.
"""
def states_of(m)
  m.current.states
end

@doc """
log_of: every record a machine has logged, oldest first.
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

def shown(schema, path, v)
  if v != nil and secret?(schema, path)
    REDACTED
  else
    v
  end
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

def due?(r, changed, moved)
  is_empty(r[:reads]) or
    any?((c) -> any?((p) -> under?(c, p), r[:reads]), changed) or
    any?((d) -> member?(d, moved), r[:after])
end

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

@doc """
prepare: a candidate's plan against the live generation, or nil when nothing moved, or {failed: [reducer, reason]} when a due reducer refused.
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

def logged(m, keep, e)
  if keep
    machine(**m, log: append(m.log, [e]))
  else
    m
  end
end

def refuse(m, at, cause, keep, stage, subscriber, reason, diff)
  next = live_generation(m) + 1
  o = refused_at(next, stage, subscriber, reason)
  {machine: logged(m, keep, entry(next, cause, at, diff, o)), outcome: o}
end

def recent(applies, at, window)
  filter((t) -> at - t < window, applies)
end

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

@doc """
held_transaction: a transaction run with the machine marked busy, so a submit from inside a step is refused as reentrant rather than queued.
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

@doc """
runner: an effects outbox that runs each keyed effect once and quarantines a subscriber whose effects fail threshold times in a row.

    runner(3).threshold #=> 3
"""
def runner(threshold)
  outbox(blue::max(threshold, 1), [], {}, {}, {})
end

@doc """
enqueue: an outbox holding the keyed effects it has not run or held yet.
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
"""
def release(box, subscriber)
  outbox(
    **box,
    quarantined: dissoc(box.quarantined, subscriber),
    failures: dissoc(box.failures, subscriber)
  )
end

def tried(apply, e)
  res = apply(e)
  if kyohi::result?(res) and not ok?(res)
    second(kyohi::refusal_of(res))
  end
rescue err
  "panicked: #{err.message}"
end

@doc """
drain: each pending effect applied in order: {outbox:, report:}. enqueue never holds an effect already run, so each key runs once; a quarantined subscriber's effect is held, a failure stays pending and counts toward its subscriber's breaker, and the rest proceed.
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

VECTORS_SHA256 = "652a2217c809841f4937946e5c6a04067d3207669cc814dc5efcb90299ffb3f6"

def vectors_text()
  fixture("settei/live", "vectors.json")
end

def hits?(want, snapshot)
  want != nil and
    any?((e) -> get(snapshot, first(e)) == e[1], map_entries(want))
end

def probe_text(p)
  "g=#{to_s(p[:g])};slice=#{p[:slice]};deps=#{p[:deps]};re=#{p[:re]}"
end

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

@doc """
case_problems: every expectation of one conformance vector its run does not meet, each named by case and step; registration errors compared by kind and names.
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
