# bidama-settei

settei (設定): settings — a program's settings resolved the shikumi way: prescribed defaults, then the file (`$<APP>_CONFIG`, else `$XDG_CONFIG_HOME` or `~/.config/<app>/<app>.yaml`, read as YAML, or as JSON with `<APP>_CONFIG_FORMAT=json`), then `<APP>_` environment variables with `__` for nesting; an unknown key, a wrong type and an undeclared flag each refused, all at once

settei (設定): a blue bidama: settings — a program's settings resolved the shikumi way

## Use

In a project's Bluefile:

```
source("bidama-settei", "github:pleme-io/bidama-settei", "bidamas")
```

Then run `blue lock .` and load it from a `.b` file:

```
use("settei", ...)
```

## Develop

```
nix flake check
BLUE_PATH=bidamas blue test bidamas/settei/settei.b
```

`nix flake update blue` takes a new blue.

## Model presence

`settei::presence` reports which model hosts a program can reach (the model-socket contract's `ModelPresence`, revision 1.2) and gates features on it. Probes are passive: they read the environment names the config names and the metadata of the files it names. A key file is checked for existence and readability, never read. `ANTHROPIC_API_KEY` is never a source.

A program turns it on in its core model and its config:

```
model = {port: settei::knob(8080), models: settei::presence_group()}
s = settei::settle("app", model, doc, lookup)
s[:config].models.claude.state
settei::presence::gate({"needs" => ["claude"], "trust" => "declared"}, settei::presence::of(s[:config].models))
```

The group is off by default: nothing is probed and every `state` stays `off`. `APP_MODELS__ENABLED=true` (or `models.enabled: true` in the file, or `--models-enabled`) turns it on. Each `state` knob is set only by the `:detected` layer, the lowest layer, and `sources` records `:detected`. A model without the group settles exactly as before.

The contract's vectors and schema are vendored under `bidamas/settei/presence/fixtures/`, pinned by the contract's `CONTRACT.b3`. The contract's types (closed sets, `problems_*`, `decode_*`) are generated into `settei::presence::contract` and never edited by hand; `checks.presence-contract-fresh` fails when they drift from the schema. Regenerate them:

```
nix run github:pleme-io/forge-gen -- render --target blue-types \
  --input bidamas/settei/presence/fixtures/model-socket.schema.yaml \
  --out bidamas/settei/presence/contract/contract.b --package contract
```

## The live-config gate

`gen/live-gate.b` counts config read outside the live reducer model (the live-config design, plan row 6) per rule and file, and judges the counts with hadome against a baseline (`--baseline PATH`, default `live-config.baseline` in the working directory). The fleet's baseline names every repository, so it is kept outside this public repository: a new key or a grown count is red, a fall is red until banked.

```
blue run gen/live-gate.b -- --fleet ~/code/github/pleme-io
blue run gen/live-gate.b -- --repo ~/code/github/pleme-io/<repo>
```

The gate is also the flake app `live-gate` (`nix run github:pleme-io/bidama-settei#live-gate -- ...`). A push runs it with `--prepush`, from the repo-forge `.githooks/pre-push` row: a new key, a grown count, a blind place and an absent ledger are red; a fall passes and prints its bank command. The hook reads the ledger at `$PLEME_LIVE_CONFIG_BASELINE`, by default the fleet checkout's `nix/docs/live-config.baseline`. `PLEME_LIVE_GATE_OFF=1 git push` skips it once, and says so. A worktree is judged as the repository it was added from; `--as NAME` names one outright.

Bank a fall: add `--record`. A new key or a raise: `--record --receipt "<kind>: <why>"`. A file that must read config outside the model carries `live-config-waiver: <reason>`.

## History

Split from pleme-io/blue's `bidamas/settei` with its history.
