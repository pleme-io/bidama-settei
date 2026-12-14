@moduledoc """
settei::control (制) — agents drive a running settei::live machine inside the LIVE-CONTROL security frame, the same contract pleme-hotswap's `control` implements in Rust and shikumi-go's `live` in Go, held to one shared vector file.

A control is a declared field an actor may change while the program runs, in one of three tiers: a value (set within its ceiling), a rule (proposed into shadow, observed, then promoted) or a program (installed only from a reviewed catalog entry that passed the harness and stays inside the control's sandbox). Every action is signed by an `agent:<name>` or `operator:<name>` principal and checked by the verifier, and a nonce that is not past the last one is a replay. An agent writes only a control it holds a grant for; credential, approval, destroy, replace, capability and security_policy controls are operator-only, and a registration fault refuses its own entry and lets the rest proceed. Candidate checks run before commit (and as the machine's validator, so a file edit meets them too); live checks run per tick and revert to the last attested-good generation with a page. Every write and refusal is a receipt with secrets redacted; a kill switch (all, per agent, or the config key) stops agent writes and leaves operator writes and the process running, and only an operator revives. The surface exports as the factory's live_control declaration, a restart-class control as an FD-13r gap.

    sealed_kinds #=> %w[credential approval destroy replace capability security_policy]
"""

use("fairu", [:fixture])
use("kyohi", %i[ok ok? refusal refused value])
use("moji", [:trim])
use("retsu", %i[enumerate flat_map is_empty size])
use("settei/live")

record receipt(
  seq,
  generation,
  actor,
  verb,
  control,
  value,
  kind,
  gate,
  reason,
  page
)

record controller(
  machine,
  controls,
  grants,
  checks,
  kill_switch,
  agent_writes,
  catalog,
  verify,
  apply,
  fields,
  killed_all,
  killed,
  nonces,
  shadows,
  good,
  since_good,
  receipts
)

@doc """
sealed_kinds: the control kinds no agent may ever write, whatever a declaration grants; the same list the factory judge seals.

    member?("approval", sealed_kinds) #=> true
"""
def sealed_kinds()
  %w[credential approval destroy replace capability security_policy]
end

@doc """
tiers: the closed set of control tiers.

    tiers #=> %w[value rule program]
"""
def tiers()
  %w[value rule program]
end

@doc """
gates: every gate an action can be refused at, in pipeline order.

    size(gates) #=> 15
"""
def gates()
  %w[
    identity
    replay
    kill
    control
    capability
    tier
    ceiling
    shadow
    catalog
    harness
    sandbox
    kensa
    prepare
    live_check
    signal
  ]
end

def nonempty?(s)
  s != nil and trim(to_s(s)) != ""
end

@doc """
ceiling_of: a ceiling's text as a numeric range lo..hi or a set a|b|c, or nil for empty text or a range whose bounds are reversed.

    ceiling_of("0.8..0.99")[:lo] #=> 0.8
"""
def ceiling_of(text)
  t = trim(to_s(text or ""))
  if t == ""
    nil
  else
    parts = split(t, "..")
    lo = if size(parts) == 2
      settei::live::number_of(trim(parts[0]))
    end
    hi = if size(parts) == 2
      settei::live::number_of(trim(parts[1]))
    end
    if lo != nil and hi != nil
      if lo <= hi
        {lo:, hi:}
      end
    else
      {one_of: map(trim, split(t, "|"))}
    end
  end
end

@doc """
admits: nil when a ceiling admits a value, else the reason it does not.

    [admits(ceiling_of("1..2"), "1.5"), admits(ceiling_of("a|b"), "c")] #=> [nil, "c is not one of a|b"]
"""
def admits(ceil, v)
  if ceil[:one_of] != nil
    if member?(v, ceil[:one_of])
      nil
    else
      "#{v} is not one of #{join(ceil[:one_of], "|")}"
    end
  else
    n = settei::live::number_of(trim(to_s(v)))
    if n.nil?
      "#{v} is not a number"
    elsif n < ceil[:lo] or n > ceil[:hi]
      "#{to_s(n)} is outside #{to_s(ceil[:lo])}..#{to_s(ceil[:hi])}"
    end
  end
end

@doc """
holds?: whether a field check holds on flat fields: lt le gt ge compare numbers, eq ne compare text, in takes a|b|c; an absent field never holds.

    [holds?({"g" => "0.9"}, "g", "ge", "0.8"), holds?({}, "g", "eq", "x")] #=> [true, false]
"""
def holds?(fields, path, op, want)
  got = get(fields, path)
  a = settei::live::number_of(got)
  b = settei::live::number_of(want)
  if got.nil?
    false
  elsif op == "eq"
    got == want
  elsif op == "ne"
    got != want
  elsif op == "in"
    member?(got, split(want, "|"))
  elsif a.nil? or b.nil?
    false
  elsif op == "lt"
    a < b
  elsif op == "le"
    a <= b
  elsif op == "gt"
    a > b
  elsif op == "ge"
    a >= b
  else
    false
  end
end

def check_on?(k, where)
  member?(where, k["on"] or [])
end

@doc """
check_fails: nil when a check holds on the fields, else its reason; a check carries a :pred function or a path, op and value.
"""
def check_fails(k, fields)
  if k[:pred] != nil
    k[:pred](fields)
  elsif holds?(fields, k["path"], k["op"], k["value"])
    nil
  else
    "#{k["path"]} #{k["op"]} #{k["value"]} does not hold (got #{to_s(get(fields, k["path"]) or "nothing")})"
  end
end

def first_failing(checks, where, fields)
  reduce(
    fn(acc, k)
      if acc != nil or not check_on?(k, where)
        acc
      else
        bad = check_fails(k, fields)
        if bad != nil
          "#{k["name"]}: #{bad}"
        end
      end
    end,
    nil,
    checks
  )
end

def control_faults(c)
  t = c["tier"]
  sealed = if member?(c["kind"], sealed_kinds)
    ["sealed"]
  else
    []
  end
  per_tier = if t == "value"
    append(
      if ceiling_of(c["ceiling"]).nil?
        ["ceiling"]
      else
        []
      end,
      if nonempty?(c["revert_signal"])
        []
      else
        ["revert_signal"]
      end
    )
  elsif t == "rule"
    append(
      if c["shadow"] == true
        []
      else
        ["shadow"]
      end,
      if nonempty?(c["revert_signal"])
        []
      else
        ["revert_signal"]
      end
    )
  else
    filter((k) -> not nonempty?(get(c, k)), %w[harness catalog sandbox])
  end
  append(sealed, per_tier)
end

@doc """
admitted: the declared controls each with its path and shadow sample count defaulted, a tier outside the set or a repeated name refused alone, and an agent-writable control with a fault kept operator-only; {controls:, refusals:}.
"""
def admitted(specs)
  reduce(
    fn(acc, c)
      entry = "control/#{c["name"]}"
      if any?((k) -> k["name"] == c["name"], acc[:controls])
        assoc(
          acc,
          :refusals,
          append(acc[:refusals], [{entry:, why: "duplicate"}])
        )
      elsif not member?(c["tier"], tiers)
        assoc(acc, :refusals, append(acc[:refusals], [{entry:, why: "tier"}]))
      else
        faults = if c["agent"] == true
          control_faults(c)
        else
          []
        end
        kept = {
          **c,
          "path" => c["path"] or c["name"],
          "shadow_samples" => c["shadow_samples"] or 3,
          "agent" => c["agent"] == true and is_empty(faults)
        }
        {
          controls: append(acc[:controls], [kept]),
          refusals: append(acc[:refusals], map((w) -> {entry:, why: w}, faults))
        }
      end
    end,
    {controls: [], refusals: []},
    specs or []
  )
end

def agent_writable?(controls, name)
  any?((k) -> k["name"] == name and k["agent"] == true, controls)
end

def admitted_grants(grants, controls)
  reduce(
    fn(acc, g)
      entry = "capability/#{g["principal"]}"
      if not starts_with?(g["principal"] or "", "agent:")
        assoc(
          acc,
          :refusals,
          append(acc[:refusals], [{entry:, why: "principal"}])
        )
      elsif not nonempty?(g["signed_by"])
        assoc(
          acc,
          :refusals,
          append(acc[:refusals], [{entry:, why: "signed_by"}])
        )
      else
        names = g["controls"] or []
        bad = filter((n) -> not agent_writable?(controls, n), names)
        {
          grants: append(
            acc[:grants],
            [
              {
                **g,
                "controls" => filter((n) -> agent_writable?(controls, n), names)
              }
            ]
          ),
          refusals: append(
            acc[:refusals],
            map((n) -> {entry:, why: "grant:#{n}"}, bad)
          )
        }
      end
    end,
    {grants: [], refusals: []},
    grants or []
  )
end

def surface_faults(controls, grants, checks, kill_switch)
  if not any?((k) -> k["agent"] == true, controls)
    []
  else
    flat_map(
      [
        [is_empty(grants), "capabilities"],
        [not any?((k) -> check_on?(k, "candidate"), checks), "check:candidate"],
        [not any?((k) -> check_on?(k, "live"), checks), "check:live"],
        [not nonempty?(kill_switch), "kill_switch"]
      ],
      fn(p)
        if p[0]
          [p[1]]
        else
          []
        end
      end
    )
  end
end

@doc """
build: a controller over a new settei::live machine and its registration refusals: {controller:, refusals:}. surface is the declaration shape (controls, capabilities, checks, kill_switch); opts: catalog, verify (actor, message, signature -> true or false), apply (snapshot, path, value -> snapshot), fields (snapshot -> flat fields), reducers and the machine's own options.

    build([], {"g" => "0.9"}, {"controls" => []}, {verify: (_a, _m, _s) -> false})[:refusals] #=> []
"""
def build(schema, initial, surface, opts?)
  o = opts or {}
  fields_of = o[:fields] or ((s) -> s)
  a = admitted(surface["controls"])
  g = admitted_grants(surface["capabilities"], a[:controls])
  checks = surface["checks"] or []
  faults = surface_faults(
    a[:controls],
    g[:grants],
    checks,
    surface["kill_switch"]
  )
  own = o[:validate]
  validate = fn(s)
    first_bad = if own.nil?
      nil
    else
      own(s)
    end
    if first_bad != nil
      first_bad
    else
      bad = first_failing(checks, "candidate", fields_of(s))
      if bad != nil
        "kensa #{bad}"
      end
    end
  end
  m = settei::live::register(
    schema,
    o[:reducers] or [],
    initial,
    {**o, validate:, fields: fields_of}
  )
  {
    controller: controller(
      m,
      a[:controls],
      g[:grants],
      checks,
      if nonempty?(surface["kill_switch"])
        surface["kill_switch"]
      end,
      if is_empty(faults)
        nil
      else
        join(faults, ",")
      end,
      reduce((acc, e) -> assoc(acc, e["id"], e), {}, o[:catalog] or []),
      o[:verify],
      o[:apply] or ((s, p, v) -> assoc(s, p, v)),
      fields_of,
      false,
      [],
      {},
      {},
      m.current,
      [],
      []
    ),
    refusals: append(
      append(a[:refusals], g[:refusals]),
      map((w) -> {entry: "surface", why: w}, faults)
    )
  }
end

@doc """
message: the text an action's signature covers: actor, verb, control, value and nonce, one per line.

    message({"actor" => "agent:a", "verb" => "set", "control" => "g", "value" => "1", "nonce" => 2}) #=> join(%w[agent:a set g 1 2], line_break)
"""
def message(a)
  join(
    [a["actor"], a["verb"], a["control"], to_s(a["value"]), to_s(a["nonce"])],
    line_break
  )
end

def generation(c)
  settei::live::live_generation(c.machine)
end

def control_named(c, name)
  find(c.controls, (k) -> k["name"] == name)
end

def shown(c, control, v)
  k = control_named(c, control)
  if k != nil and settei::live::secret?(c.machine.schema, k["path"])
    "<redacted>"
  else
    to_s(v or "")
  end
end

def recorded(c, g, actor, verb, control, v, kind, gate, reason, page)
  r = receipt(
    size(c.receipts) + 1,
    g,
    actor,
    verb,
    control,
    shown(c, control, v),
    kind,
    gate,
    reason,
    page
  )
  {controller: controller(**c, receipts: append(c.receipts, [r])), receipt: r}
end

def refuse(c, a, gate, reason)
  recorded(
    c,
    generation(c),
    a["actor"],
    a["verb"],
    a["control"],
    a["value"],
    "refused",
    gate,
    reason,
    false
  )
end

def killed_by_config?(c)
  if c.kill_switch.nil?
    false
  else
    v = get((c.fields)(c.machine.current.snapshot), c.kill_switch)
    v != nil and member?(downcase(trim(to_s(v))), %w[false off 0 no])
  end
end

@doc """
killed?: whether agent writes by this actor are switched off, for every agent, for it alone, or by the config key.
"""
def killed?(c, actor)
  c.killed_all or member?(actor, c.killed) or killed_by_config?(c)
end

def tier_fits?(tier, verb, agent)
  verb == "set" and (tier == "value" or not agent) or
    tier == "rule" and member?(verb, %w[propose promote]) or
    tier == "program" and verb == "install"
end

def tier_how(tier)
  get(
    {
      "value" => "set",
      "rule" => "propose, then promote",
      "program" => "install"
    },
    tier
  )
end

def granted?(c, actor, k)
  k["agent"] == true and
    any?(
      (g) -> g["principal"] == actor and member?(k["name"], g["controls"]),
      c.grants
    )
end

def install_fault(c, k, v)
  e = get(c.catalog, v)
  allowed = filter((s) -> s != "", map(trim, split(k["sandbox"] or "", ",")))
  extra = if e.nil?
    []
  else
    filter((s) -> not member?(s, allowed), e["sandbox"] or [])
  end
  if e.nil?
    ["catalog", "#{v} is not in the catalog"]
  elsif e["reviewed"] != true
    ["catalog", "#{v} is not reviewed"]
  elsif e["harness"] != true
    ["harness", "#{v} has not passed the harness"]
  elsif not is_empty(extra)
    ["sandbox", "#{v} asks for #{join(extra, ",")} beyond the sandbox"]
  end
end

def promote_fault(c, k, v)
  s = get(c.shadows, k["name"])
  if s.nil?
    ["shadow", "nothing is in shadow"]
  elsif s[:value] != v
    ["shadow", "the promoted value is not the one in shadow"]
  elsif s[:diverged]
    ["shadow", "the shadow diverged"]
  elsif s[:samples] < k["shadow_samples"]
    [
      "shadow",
      "the shadow has #{to_s(s[:samples])} of #{to_s(k["shadow_samples"])} samples"
    ]
  end
end

def gate_fault(c, a, k, agent)
  verb = a["verb"]
  v = a["value"]
  if agent and c.agent_writes != nil
    ["capability", "the surface refuses agent writes: #{c.agent_writes}"]
  elsif agent and not granted?(c, a["actor"], k)
    ["capability", "#{a["actor"]} holds no grant for #{k["name"]}"]
  elsif not tier_fits?(k["tier"], verb, agent)
    ["tier", "an agent writes a #{k["tier"]} control by #{tier_how(k["tier"])}"]
  elsif agent and
      k["tier"] == "value" and
      admits(ceiling_of(k["ceiling"]), v) != nil
    ["ceiling", admits(ceiling_of(k["ceiling"]), v)]
  elsif verb == "install" and v != "off"
    install_fault(c, k, v)
  elsif verb == "promote"
    promote_fault(c, k, v)
  end
end

def kill_or_revive(c, a, operator)
  scope = a["control"]
  agent_scope = starts_with?(scope, "agent:")
  if a["verb"] == "revive" and not operator
    refuse(c, a, "capability", "only an operator turns agent writes back on")
  elsif scope != "all" and not agent_scope
    refuse(c, a, "control", "#{a["verb"]} takes all or agent:<name>")
  else
    kill = a["verb"] == "kill"
    next = if scope == "all"
      controller(**c, killed_all: kill)
    elsif kill
      controller(
        **c,
        killed: append(filter((x) -> x != scope, c.killed), [scope])
      )
    else
      controller(**c, killed: filter((x) -> x != scope, c.killed))
    end
    recorded(
      next,
      generation(c),
      a["actor"],
      a["verb"],
      scope,
      a["value"],
      if kill
        "killed"
      else
        "revived"
      end,
      nil,
      "",
      false
    )
  end
end

def committed_by(c, a, k, agent, candidate)
  t = settei::live::submit(c.machine, candidate, {cause: a["actor"]})
  o = t[:outcome]
  kind = settei::live::outcome_kind(o)
  if kind == "committed"
    after = controller(
      **c,
      machine: t[:machine],
      shadows: if a["verb"] == "promote"
        dissoc(c.shadows, k["name"])
      else
        c.shadows
      end,
      since_good: if agent
        append(c.since_good, [k["name"]])
      else
        c.since_good
      end
    )
    recorded(
      after,
      generation(after),
      a["actor"],
      a["verb"],
      a["control"],
      a["value"],
      "committed",
      nil,
      "",
      false
    )
  elsif kind == "unchanged"
    recorded(
      c,
      generation(c),
      a["actor"],
      a["verb"],
      a["control"],
      a["value"],
      "unchanged",
      nil,
      "",
      false
    )
  else
    refuse(controller(**c, machine: t[:machine]), a, "prepare", o.reason)
  end
end

def proposed(c, a, k, candidate)
  o = settei::live::dry_run_of(c.machine, candidate)
  if settei::live::outcome_kind(o) == "refused"
    refuse(c, a, "prepare", o.reason)
  else
    recorded(
      controller(
        **c,
        shadows: assoc(
          c.shadows,
          k["name"],
          {value: a["value"], samples: 0, diverged: false}
        )
      ),
      generation(c),
      a["actor"],
      a["verb"],
      a["control"],
      a["value"],
      "shadowed",
      nil,
      "",
      false
    )
  end
end

def applied(c, a, k, agent)
  candidate = (c.apply)(c.machine.current.snapshot, k["path"], a["value"])
  bad = first_failing(c.checks, "candidate", (c.fields)(candidate))
  if bad != nil
    refuse(c, a, "kensa", bad)
  elsif a["verb"] == "propose"
    proposed(c, a, k, candidate)
  else
    committed_by(c, a, k, agent, candidate)
  end
end

def acted(c, a, agent, operator)
  k = control_named(c, a["control"])
  fault = if k != nil
    gate_fault(c, a, k, agent)
  end
  if member?(a["verb"], %w[kill revive])
    kill_or_revive(c, a, operator)
  elsif agent and killed?(c, a["actor"])
    refuse(c, a, "kill", "agent writes are switched off")
  elsif k.nil?
    refuse(c, a, "control", "#{a["control"]} is not a declared control")
  elsif fault != nil
    refuse(
      if fault[0] == "shadow" and fault[1] == "the shadow diverged"
        controller(**c, shadows: dissoc(c.shadows, k["name"]))
      else
        c
      end,
      a,
      fault[0],
      fault[1]
    )
  else
    applied(c, a, k, agent)
  end
end

@doc """
act: one signed action through the frame: {controller:, receipt:}. The action is a map with actor, verb (set, propose, promote, install, kill, revive), control, value, nonce and signature; a refusal names its gate and changes nothing but the receipt log and the actor's last nonce.
"""
def act(c, a)
  actor = a["actor"] or ""
  agent = starts_with?(actor, "agent:")
  operator = starts_with?(actor, "operator:")
  sig = a["signature"]
  last = get(c.nonces, actor)
  if not agent and not operator
    refuse(c, a, "identity", "a principal is agent:<name> or operator:<name>")
  elsif sig.nil? or sig == ""
    refuse(c, a, "identity", "an anonymous action is refused")
  elsif c.verify.nil? or not (c.verify)(actor, message(a), sig)
    refuse(c, a, "identity", "the signature does not verify for #{actor}")
  elsif last != nil and a["nonce"] <= last
    refuse(
      c,
      a,
      "replay",
      "nonce #{to_s(a["nonce"])} is not past the last one seen"
    )
  else
    acted(
      controller(**c, nonces: assoc(c.nonces, actor, a["nonce"])),
      a,
      agent,
      operator
    )
  end
end

@doc """
observe: one shadow observation of a rule: {controller:, samples:}, or a kyohi refusal when nothing is in shadow; a false observation marks the shadow diverged.
"""
def observe(c, name, fine)
  s = get(c.shadows, name)
  if s.nil?
    refused(refusal(:no_shadow, "#{name} has nothing in shadow"))
  else
    n = {
      value: s[:value],
      samples: s[:samples] + 1,
      diverged: s[:diverged] or not fine
    }
    ok(
      {
        controller: controller(**c, shadows: assoc(c.shadows, name, n)),
        samples: n[:samples]
      }
    )
  end
end

def reverted(c, why, gate, control)
  good = c.good
  if good.n == generation(c)
    recorded(
      c,
      generation(c),
      "system",
      "revert",
      control,
      "",
      "refused",
      gate,
      "#{why}; no attested-good generation to revert to",
      true
    )
  else
    t = settei::live::submit(
      c.machine,
      good.snapshot,
      {cause: "revert:#{gate}:#{why}"}
    )
    kind = settei::live::outcome_kind(t[:outcome])
    if member?(kind, %w[committed unchanged])
      after = controller(
        **c,
        machine: t[:machine],
        good: t[:machine].current,
        since_good: []
      )
      recorded(
        after,
        generation(after),
        "system",
        "revert",
        control,
        to_s(good.n),
        if kind == "committed"
          "reverted"
        else
          "unchanged"
        end,
        gate,
        why,
        true
      )
    else
      recorded(
        c,
        generation(c),
        "system",
        "revert",
        control,
        to_s(good.n),
        "refused",
        gate,
        "#{why}; the revert was refused: #{t[:outcome].reason}",
        true
      )
    end
  end
end

@doc """
tick: the live checks on the live state: {controller:, receipt: nil} with the live generation now attested good, or a revert to the last attested-good generation with a paging receipt.
"""
def tick(c)
  live = c.machine.current
  bad = find(
    c.checks,
    fn(k)
      check_on?(k, "live") and check_fails(k, (c.fields)(live.snapshot)) != nil
    end
  )
  if bad.nil?
    {controller: controller(**c, good: live, since_good: []), receipt: nil}
  else
    reverted(
      c,
      "#{bad["name"]}: #{check_fails(bad, (c.fields)(live.snapshot))}",
      "live_check",
      bad["name"]
    )
  end
end

@doc """
signal: a revert signal: a revert to the last attested-good generation when an agent change guarded by that signal is pending, else {controller:, receipt: nil}.
"""
def signal(c, name)
  hit = any?(
    fn(n)
      k = control_named(c, n)
      k != nil and k["revert_signal"] == name
    end,
    c.since_good
  )
  if hit
    reverted(c, name, "signal", name)
  else
    {controller: c, receipt: nil}
  end
end

def present(pairs)
  reduce(
    fn(acc, p)
      if p[1].nil?
        acc
      else
        assoc(acc, p[0], p[1])
      end
    end,
    {},
    pairs
  )
end

@doc """
live_class?: whether a reload class applies with no restart.

    [live_class?(:rebind), live_class?(:restart)] #=> [true, false]
"""
def live_class?(class)
  member?(class, %i[hot rebind])
end

@doc """
declaration: the surface as the factory's live_control section: each control with live derived from its reload class, the admitted grants, the checks and the kill switch.
"""
def declaration(c)
  schema = c.machine.schema
  present(
    [
      [
        "controls",
        map(
          fn(k)
            present(
              [
                ["name", k["name"]],
                ["tier", k["tier"]],
                ["kind", k["kind"]],
                [
                  "live",
                  live_class?(settei::live::class_of(schema, k["path"]))
                ],
                ["agent", k["agent"]],
                ["ceiling", k["ceiling"]],
                ["revert_signal", k["revert_signal"]],
                [
                  "shadow",
                  if k["tier"] == "rule"
                    k["shadow"] == true
                  end
                ],
                ["harness", k["harness"]],
                ["catalog", k["catalog"]],
                ["sandbox", k["sandbox"]]
              ]
            )
          end,
          c.controls
        )
      ],
      [
        "capabilities",
        map(
          fn(g)
            {
              "principal" => g["principal"],
              "signed_by" => g["signed_by"],
              "controls" => g["controls"]
            }
          end,
          c.grants
        )
      ],
      [
        "checks",
        map((k) -> {"name" => k["name"], "on" => k["on"] or []}, c.checks)
      ],
      ["kill_switch", c.kill_switch]
    ]
  )
end

@doc """
gaps: the restart-only controls of a declaration, as FD-13r entries.

    gaps({"controls" => [{"name" => "tick", "live" => false}]}) #=> ["control/tick"]
"""
def gaps(d)
  map(
    (k) -> "control/#{k["name"]}",
    filter((k) -> k["live"] != true, d["controls"] or [])
  )
end

@doc """
kensa_op: the check op a kensa compare operator spells, nil for one that is not compiled.

    [kensa_op(">="), kensa_op("<"), kensa_op("~")] #=> ["ge", "lt", nil]
"""
def kensa_op(text)
  get(
    {
      ">" => "gt",
      ">=" => "ge",
      "<" => "lt",
      "<=" => "le",
      "==" => "eq",
      "!=" => "ne"
    },
    text
  )
end

@doc """
negated_op: the op that holds exactly when the given one does not, for a kensa assertion with should false.

    negated_op("ge") #=> "lt"
"""
def negated_op(op)
  get(
    {
      "gt" => "le",
      "ge" => "lt",
      "lt" => "ge",
      "le" => "gt",
      "eq" => "ne",
      "ne" => "eq"
    },
    op
  )
end

def scalar_text(v)
  if string?(v)
    v
  else
    to_s(v)
  end
end

def compiled_assertion(a)
  kind = a["type"]
  path = a["property"]
  should = a["should"] != false
  op = if kind == "eq"
    "eq"
  elsif kind == "compare"
    kensa_op(a["op"])
  end
  want = if kind == "compare"
    scalar_text(a["value"])
  else
    scalar_text(a["expected"])
  end
  if path.nil?
    ["refused", "an assertion on live config names a property"]
  elsif kind == "be_in"
    allowed = map(scalar_text, a["values"] or [])
    [
      "check",
      {
        "path" => path,
        "op" => "in",
        "value" => join(allowed, "|"),
        negate: not should
      }
    ]
  elsif kind == "exists"
    [
      "check",
      {
        pred: fn(f)
          if get(f, path) != nil == should
            nil
          elsif should
            "#{path} is absent"
          else
            "#{path} is present"
          end
        end,
        "path" => path
      }
    ]
  elsif op.nil?
    [
      "refused",
      "assertion #{to_s(kind)} #{to_s(a["op"] or "")} is not compiled to a live check"
    ]
  elsif should
    ["check", {"path" => path, "op" => op, "value" => want}]
  else
    ["check", {"path" => path, "op" => negated_op(op), "value" => want}]
  end
end

def negated_in(chk)
  path = chk["path"]
  allowed = split(chk["value"], "|")
  fn(f)
    v = get(f, path)
    if v != nil and member?(v, allowed)
      "#{path} is #{v}, which a kensa control forbids"
    end
  end
end

@doc """
kensa_checks: kensa controls whose checks read the `config` resource, compiled to the frame's in-memory checks: each assertion becomes one check named by the control id (and its ordinal when there are several), run on the candidate and the live state unless on names one, carrying the control's NIST tags. eq, be_in, compare and exists compile; a check on another resource or another assertion type is refused alone, so the rest still guard. Answers {checks:, refused:}.

    size(kensa_checks([{"id" => "c1", "checks" => [{"resource" => "config", "assertions" => [{"type" => "eq", "property" => "mode", "expected" => "on"}]}]}])[:checks]) #=> 1
"""
def kensa_checks(controls, on?)
  where = on or %w[candidate live]
  reduce(
    fn(acc, c)
      id = c["id"]
      nist = (c["tags"] or {})["nist"] or []
      asserts = flat_map(
        c["checks"] or [],
        fn(k)
          if k["resource"] == "config"
            map((a) -> ["ok", a], k["assertions"] or [])
          else
            [["resource", k["resource"]]]
          end
        end
      )
      many = size(asserts) > 1
      reduce(
        fn(inner, pair)
          i = pair[0]
          item = pair[1]
          name = if many
            "#{id}##{to_s(i)}"
          else
            id
          end
          if item[0] == "resource"
            assoc(
              inner,
              :refused,
              append(
                inner[:refused],
                [
                  {
                    entry: name,
                    why: "resource #{to_s(item[1])} is not live config"
                  }
                ]
              )
            )
          else
            got = compiled_assertion(item[1])
            if got[0] == "refused"
              assoc(
                inner,
                :refused,
                append(inner[:refused], [{entry: name, why: got[1]}])
              )
            else
              chk = got[1]
              base = if chk[:negate] == true
                {pred: negated_in(chk), "path" => chk["path"]}
              else
                dissoc(chk, :negate)
              end
              assoc(
                inner,
                :checks,
                append(
                  inner[:checks],
                  [{**base, "name" => name, "on" => where, "nist" => nist}]
                )
              )
            end
          end
        end,
        acc,
        enumerate(asserts)
      )
    end,
    {checks: [], refused: []},
    controls
  )
end

@doc """
receipt_event: a receipt as the message a factory publishes on its FACTORY stream: the subject factory.control.receipt.<factory> and a JSON payload with every receipt field and the factory's name.

    receipt_event("integrations", receipt(1, 0, "operator:o", "set", "tick", "30", "committed", nil, "", false))["subject"] #=> "factory.control.receipt.integrations"
"""
def receipt_event(factory, r)
  {
    "subject" => "factory.control.receipt.#{factory}",
    "payload" => json_stringify(
      {
        "factory" => factory,
        "seq" => r.seq,
        "generation" => r.generation,
        "actor" => r.actor,
        "verb" => r.verb,
        "control" => r.control,
        "value" => r.value,
        "kind" => r.kind,
        "gate" => r.gate,
        "reason" => r.reason,
        "page" => r.page
      }
    )
  }
end

@doc """
control_subject: the subject a factory's control actions arrive on.

    control_subject("integrations") #=> "factory.control.action.integrations"
"""
def control_subject(factory)
  "factory.control.action.#{factory}"
end

@doc """
action_of: a control message's payload as an action map, or nil for a payload that is not a JSON object.

    action_of("{\"actor\":\"operator:o\"}")["actor"] #=> "operator:o"
"""
def action_of(payload)
  doc = json_read(payload) rescue nil
  if map?(doc)
    doc
  end
end

VECTORS_SHA256 = "545e72a91d0f8615705305a8cf2ce5b36491dca86998e722fa868cc467bba793"

def vectors_text()
  fixture("settei/control", "vectors.json")
end

def vector_schema(c)
  map(
    fn(r)
      settei::live::rule(
        r["prefix"],
        settei::live::class_named(r["class"]),
        {secret: r["secret"]}
      )
    end,
    c["schema"]
  )
end

def key_verifier(keys)
  fn(actor, msg, sig)
    k = get(keys, actor)
    k != nil and digest_hex("sha256", join([k, msg], line_break)) == sig
  end
end

def signed_action(spec, keys)
  a = {
    "actor" => spec["actor"],
    "verb" => spec["verb"],
    "control" => spec["control"],
    "value" => spec["value"],
    "nonce" => spec["nonce"]
  }
  k = if spec["sign"] == "good"
    get(keys, spec["actor"])
  elsif spec["sign"] == "bad"
    "k-wrong"
  end
  if k.nil?
    a
  else
    assoc(
      a,
      "signature",
      digest_hex("sha256", join([k, message(a)], line_break))
    )
  end
end

def receipt_problems(tag, e, r, g)
  append(
    append(
      if e["kind"].nil?
        []
      else
        settei::live::mismatch(tag, "kind (#{r.reason})", e["kind"], r.kind)
      end,
      settei::live::mismatch(tag, "gate (#{r.reason})", e["gate"], r.gate)
    ),
    append(
      if e["generation"].nil?
        []
      else
        settei::live::mismatch(tag, "generation", e["generation"], g)
      end,
      if e["page"].nil?
        []
      else
        settei::live::mismatch(tag, "page", e["page"], r.page)
      end
    )
  )
end

def fields_problems(tag, want, c)
  live = c.machine.current.snapshot
  flat_map(
    map_entries(want or {}),
    fn(kv)
      settei::live::mismatch(tag, "field #{kv[0]}", kv[1], get(live, kv[0]))
    end
  )
end

def step_run(c, step, keys, tag)
  e = step["expect"]
  if step["act"] != nil
    t = act(c, signed_action(step["act"], keys))
    n = t[:controller]
    cause = n.machine.current.cause
    {
      controller: n,
      problems: append(
        receipt_problems(tag, e, t[:receipt], generation(n)),
        if e["cause"].nil?
          []
        else
          settei::live::mismatch(tag, "cause", e["cause"], cause)
        end
      )
    }
  elsif step["file"] != nil
    t = settei::live::submit(
      c.machine,
      {**c.machine.current.snapshot, **step["file"]},
      {cause: "file", at: 0}
    )
    n = controller(**c, machine: t[:machine])
    {
      controller: n,
      problems: append(
        settei::live::mismatch(
          tag,
          "file outcome",
          e["outcome"],
          settei::live::outcome_kind(t[:outcome])
        ),
        settei::live::mismatch(
          tag,
          "file generation",
          e["generation"],
          generation(n)
        )
      )
    }
  elsif step["observe"] != nil
    res = observe(c, step["observe"]["control"], step["observe"]["ok"])
    if e["error"] == true
      {
        controller: c,
        problems: settei::live::mismatch(tag, "observe fails", false, ok?(res))
      }
    elsif ok?(res)
      {
        controller: value(res)[:controller],
        problems: settei::live::mismatch(
          tag,
          "samples",
          e["samples"],
          value(res)[:samples]
        )
      }
    else
      {
        controller: c,
        problems: ["#{tag}: observe refused: #{second(kyohi::refusal_of(res))}"]
      }
    end
  else
    t = if step["tick"] != nil
      tick(c)
    else
      signal(c, step["signal"])
    end
    n = t[:controller]
    r = t[:receipt]
    {
      controller: n,
      problems: if e.nil? and r.nil?
        []
      elsif e != nil and r != nil
        receipt_problems(tag, e, r, generation(n))
      else
        ["#{tag}: want #{to_s(e)}, got #{to_s(r)}"]
      end
    }
  end
end

def sorted_refusals(rs)
  sort_keyed(
    (t) -> t,
    map((r) -> "#{r[:entry] or r["entry"]} #{r[:why] or r["why"]}", rs)
  )
end

def case_problems(c, keys)
  name = c["name"]
  built = build(
    vector_schema(c),
    c["initial"],
    c["surface"],
    {
      catalog: c["catalog"],
      verify: key_verifier(keys),
      apply: (s, p, v) -> assoc(s, p, v)
    }
  )
  ctl = built[:controller]
  reg = append(
    settei::live::mismatch(
      name,
      "refusals",
      sorted_refusals(c["register"]["refusals"]),
      sorted_refusals(built[:refusals])
    ),
    settei::live::mismatch(
      name,
      "agent writes",
      c["register"]["agent_writes"],
      ctl.agent_writes or "ok"
    )
  )
  run = reduce(
    fn(acc, pair)
      tag = "#{name} step #{to_s(pair[0])}"
      t = step_run(acc[:controller], pair[1], keys, tag)
      want = if pair[1]["expect"] != nil and pair[1]["expect"]["fields"] != nil
        pair[1]["expect"]["fields"]
      else
        pair[1]["fields"]
      end
      {
        controller: t[:controller],
        problems: append(
          append(acc[:problems], t[:problems]),
          fields_problems(tag, want, t[:controller])
        )
      }
    end,
    {controller: ctl, problems: []},
    enumerate(c["steps"])
  )
  final = run[:controller]
  receipts = if c["receipts"].nil?
    []
  else
    settei::live::mismatch(
      name,
      "receipts",
      c["receipts"],
      map(
        fn(r)
          present(
            [
              ["seq", r.seq],
              ["kind", r.kind],
              ["gate", r.gate],
              ["actor", r.actor],
              ["control", r.control],
              ["value", r.value]
            ]
          )
        end,
        final.receipts
      )
    )
  end
  decl = if c["declaration"].nil?
    []
  else
    d = declaration(final)
    append(
      settei::live::mismatch(name, "declaration", c["declaration"], d),
      settei::live::mismatch(name, "gaps", c["gaps"], gaps(d))
    )
  end
  append(append(reg, run[:problems]), append(receipts, decl))
end

test "the shared control vector file is the one the Rust and Go suites read, byte for byte"
  assert digest_hex("sha256", vectors_text) == VECTORS_SHA256
end

test "every control conformance vector holds, every expectation the Rust runner checks", {
  kind: :contract
}
  doc = json_read(vectors_text)
  assert doc["sealed"] == sealed_kinds
  assert doc["tiers"] == tiers
  assert doc["gates"] == gates
  assert size(doc["cases"]) >= 29
  bad = flat_map(doc["cases"], (c) -> case_problems(c, doc["keys"]))
  if not is_empty(bad)
    write_stderr(unlines(bad))
  end
  assert bad == []
end

test "each check op, a reversed range, a predicate check and a program missing its harness are judged as the contract says"
  f = {"g" => "0.9", "m" => "on"}
  assert [
    holds?(f, "g", "lt", "1"),
    holds?(f, "g", "le", "0.9"),
    holds?(f, "g", "gt", "0.5"),
    holds?(f, "g", "ge", "1"),
    holds?(f, "m", "eq", "on"),
    holds?(f, "m", "ne", "on"),
    holds?(f, "m", "in", "off|on"),
    holds?(f, "m", "lt", "1"),
    holds?(f, "x", "eq", "on"),
    holds?(f, "g", "zz", "1")
  ] == [true, true, true, false, true, false, true, false, false, false]
  assert ceiling_of("2..1").nil? and ceiling_of(" ").nil?
  assert admits(ceiling_of("a|b"), "a").nil?
  assert admits(ceiling_of("1..2"), "x") == "x is not a number"
  assert check_fails({pred: (_f) -> "no", "name" => "p"}, f) == "no"
  assert control_faults(
    {"tier" => "program", "kind" => "handler", "catalog" => "c"}
  ) == %w[harness sandbox]
  assert control_faults({"tier" => "rule", "kind" => "routing"}) ==
    %w[shadow revert_signal]
  assert control_faults(
    {
      "tier" => "value",
      "kind" => "approval",
      "ceiling" => "1..2",
      "revert_signal" => "e"
    }
  ) == ["sealed"]
  d = admitted(
    [
      {"name" => "a", "tier" => "value", "kind" => "x"},
      {"name" => "a", "tier" => "value", "kind" => "x"}
    ]
  )
  assert d[:refusals] == [{entry: "control/a", why: "duplicate"}]
end

def tiny(opts)
  get(
    build(
      [],
      {"g" => "0.9", "n" => "1"},
      {
        "controls" => [{"name" => "n", "tier" => "value", "kind" => "count"}],
        "capabilities" => [],
        "checks" => []
      },
      {verify: (_a, _m, s) -> s == "ok", **opts}
    ),
    :controller
  )
end

def op(verb, control, value, nonce)
  {
    "actor" => "operator:o",
    "verb" => verb,
    "control" => control,
    "value" => value,
    "nonce" => nonce,
    "signature" => "ok"
  }
end

test "an unchanged write, a write a reducer or the validator refuses, scoped kills and a refused revert leave receipts and keep the live state"
  c = tiny({})
  same = act(c, op("set", "n", "1", 1))
  assert same[:receipt].kind == "unchanged"
  bad_scope = act(same[:controller], op("kill", "x", "", 2))
  assert bad_scope[:receipt].gate == "control"
  killed = act(bad_scope[:controller], op("kill", "agent:a", "", 3))
  assert killed[:controller].killed == ["agent:a"]
  revived = act(killed[:controller], op("revive", "agent:a", "", 4))
  assert revived[:controller].killed == [] and
    revived[:receipt].kind == "revived"
  picky = tiny(
    {
      reducers: [
        settei::live::reducer(
          "r",
          fn(i)
            if i.snapshot["n"] == "9"
              refused(refusal(:no, "nine"))
            else
              settei::live::stepped(1)
            end
          end
        )
      ]
    }
  )
  nine = act(picky, op("set", "n", "9", 1))
  ruled = get(
    build(
      [],
      {"n" => "1"},
      {"controls" => [{"name" => "n", "tier" => "rule", "kind" => "routing"}]},
      {verify: (_a, _m, sig) -> sig == "ok", reducers: picky.machine.reducers}
    ),
    :controller
  )
  shadowed = act(ruled, op("propose", "n", "9", 1))
  assert shadowed[:receipt].gate == "prepare" and
    shadowed[:controller].shadows == {}
  assert nine[:receipt].gate == "prepare" and generation(nine[:controller]) == 0
  strict = tiny(
    {
      validate: fn(s)
        if s["n"] == "7"
          "seven"
        end
      end
    }
  )
  seven = act(strict, op("set", "n", "7", 1))
  assert seven[:receipt].gate == "prepare"
  moved = act(strict, op("set", "n", "2", 2))[:controller]
  blocked = controller(**moved, good: controller(**moved).machine.current)
  assert signal(blocked, "x")[:receipt].nil?
  back = reverted(
    controller(
      **moved,
      good: settei::live::view(0, {"g" => "0.9", "n" => "7"}, {}, "t")
    ),
    "why",
    "signal",
    "n"
  )
  assert back[:receipt].kind == "refused" and back[:receipt].page
end

test "kensa controls on live config compile to checks that refuse a breaking candidate, and a control the frame cannot judge is refused alone"
  profile = [
    {
      "id" => "fac-cm-001",
      "tags" => {"nist" => ["CM-6"]},
      "checks" => [
        {
          "resource" => "config",
          "assertions" => [
            {
              "type" => "compare",
              "property" => "tick",
              "op" => ">=",
              "value" => 5
            },
            {
              "type" => "compare",
              "property" => "tick",
              "op" => ">",
              "value" => 600,
              "should" => false
            },
            {
              "type" => "be_in",
              "property" => "mode",
              "values" => %w[shadow live]
            },
            {
              "type" => "be_in",
              "property" => "mode",
              "values" => ["off"],
              "should" => false
            },
            {"type" => "eq", "property" => "zone", "expected" => "a"},
            {
              "type" => "eq",
              "property" => "zone",
              "expected" => "b",
              "should" => false
            },
            {"type" => "exists", "property" => "zone"},
            {"type" => "exists", "property" => "debug", "should" => false},
            {"type" => "match", "property" => "zone", "expected" => "a.*"},
            {
              "type" => "compare",
              "property" => "tick",
              "op" => "~",
              "value" => 1
            },
            {"type" => "eq", "expected" => "x"}
          ]
        },
        {"resource" => "service", "assertions" => []}
      ]
    }
  ]
  k = kensa_checks(profile)
  assert size(k[:checks]) == 8
  assert map((c) -> c["nist"], k[:checks])[0] == ["CM-6"]
  assert map((r) -> r[:entry], k[:refused]) ==
    ["fac-cm-001#8", "fac-cm-001#9", "fac-cm-001#10", "fac-cm-001#11"]
  good = {"tick" => "30", "mode" => "live", "zone" => "a"}
  assert first_failing(k[:checks], "candidate", good).nil?
  assert starts_with?(
    first_failing(k[:checks], "candidate", assoc(good, "tick", "2")),
    "fac-cm-001#0"
  )
  assert starts_with?(
    first_failing(k[:checks], "live", assoc(good, "tick", "900")),
    "fac-cm-001#1"
  )
  assert starts_with?(
    first_failing(k[:checks], "candidate", assoc(good, "mode", "off")),
    "fac-cm-001#2"
  )
  assert starts_with?(
    first_failing(k[:checks], "candidate", assoc(good, "zone", "b")),
    "fac-cm-001#4"
  )
  assert starts_with?(
    first_failing(k[:checks], "candidate", dissoc(good, "zone")),
    "fac-cm-001#4"
  )
  assert starts_with?(
    first_failing(k[:checks], "candidate", assoc(good, "debug", "1")),
    "fac-cm-001#7"
  )
  only = kensa_checks(
    [
      {
        "id" => "x",
        "checks" => [
          {
            "resource" => "config",
            "assertions" => [
              {
                "type" => "be_in",
                "property" => "m",
                "values" => ["off"],
                "should" => false
              }
            ]
          }
        ]
      }
    ],
    ["live"]
  )
  assert only[:checks][0]["name"] == "x" and only[:checks][0]["on"] == ["live"]
  assert check_fails(only[:checks][0], {"m" => "off"}) ==
    "m is off, which a kensa control forbids"
  assert check_fails(only[:checks][0], {"m" => "on"}).nil?
  built = get(
    build(
      [],
      {"tick" => "30", "mode" => "live", "zone" => "a"},
      {
        "controls" => [{"name" => "tick", "tier" => "value", "kind" => "rate"}],
        "checks" => k[:checks]
      },
      {verify: (_a, _m, sig) -> sig == "ok"}
    ),
    :controller
  )
  low = act(built, op("set", "tick", "2", 1))
  assert low[:receipt].gate == "kensa" and
    starts_with?(low[:receipt].reason, "fac-cm-001#0")
end

test "every compiled assertion kind reads its own branch"
  present = compiled_assertion({"type" => "exists", "property" => "z"})[1]
  absent = nth(
    1,
    compiled_assertion(
      {"type" => "exists", "property" => "z", "should" => false}
    )
  )
  assert check_fails(present, {"z" => "1"}).nil?
  assert check_fails(present, {}) == "z is absent"
  assert check_fails(absent, {}).nil?
  assert check_fails(absent, {"z" => "1"}) == "z is present"
  assert get(
    compiled_assertion({"type" => "eq", "property" => "z", "expected" => 3})[1],
    "value"
  ) == "3"
  assert get(
    nth(
      1,
      compiled_assertion(
        {"type" => "compare", "property" => "z", "op" => "<=", "value" => 2}
      )
    ),
    "op"
  ) == "le"
  assert nth(
    0,
    compiled_assertion({"type" => "cmp", "property" => "z", "expected" => "a"})
  ) == "refused"
end

test "a receipt becomes one FACTORY stream message, and a control message becomes an action"
  r = receipt(
    3,
    7,
    "operator:o",
    "set",
    "tick",
    "30",
    "refused",
    "kensa",
    "low",
    true
  )
  e = receipt_event("integrations", r)
  doc = json_read(e["payload"])
  assert e["subject"] == "factory.control.receipt.integrations"
  assert doc["seq"] == 3 and doc["gate"] == "kensa" and doc["page"] == true
  assert doc["factory"] == "integrations"
  assert action_of("not json").nil? and action_of("[1]").nil?
  assert control_subject("x") == "factory.control.action.x"
end
