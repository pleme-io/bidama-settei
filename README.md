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

## History

Split from pleme-io/blue's `bidamas/settei` with its history.
