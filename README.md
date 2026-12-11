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

## The live-config gate

`gen/live-gate.b` counts config read outside the live reducer model (the live-config design, plan row 6) per rule and file, and judges the counts with hadome against a baseline (`--baseline PATH`, default `live-config.baseline` in the working directory). The fleet's baseline names every repository, so it is kept outside this public repository: a new key or a grown count is red, a fall is red until banked.

```
blue run gen/live-gate.b -- --fleet ~/code/github/pleme-io
blue run gen/live-gate.b -- --repo ~/code/github/pleme-io/<repo>
```

Bank a fall: add `--record`. A new key or a raise: `--record --receipt "<kind>: <why>"`. A file that must read config outside the model carries `live-config-waiver: <reason>`.

## History

Split from pleme-io/blue's `bidamas/settei` with its history.
