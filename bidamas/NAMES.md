# The bidama name ledger

Every bidama and level in this repository has a row here, carried from pleme-io/blue's `bidamas/NAMES.md` when the bidama moved.

## Moved names

| bidama | old | new | since |
|---|---|---|---|
| `settei` | `coerce_as` | `settei::scalar` | 0.1.1 |

## The ledger

| name | kanji | gloss | swept | verdict | note |
|---|---|---|---|---|---|
| `settei` | 設定 | settings — a program's settings resolved the shikumi way: prescribed defaults, then the file (`$<APP>_CONFIG`, else `$XDG_CONFIG_HOME` or `~/.config/<app>/<app>.yaml`, read as YAML, or as JSON with `<APP>_CONFIG_FORMAT=json`), then `<APP>_` environment variables with `__` for nesting; an unknown key, a wrong type and an undeclared flag each refused, all at once. Its levels: `live` (the live-config reducer machine, laws L1-L10, named as the spec and pleme-hotswap's Rust `live` module name it) and `gate` (the measure of the live-config gate, config read outside the model per rule and file, named as the live-config design's plan row 6 names it) | 2026-10-17 | KEEP | Swept 2026-10-17 over the whole pleme-io corpus (`rg --no-ignore -w -i`, control `shikumi` = 1740 files): `settei` and 設定 0 content hits, 0 repo dirs, 0 design docs, 0 `keywords.tlisp` or `org.yaml` rows. 設定 is the everyday word for a program's settings (設定ファイル). Sibling of shikumi (仕組み, the Rust config library) by job, not by sound: `se-` vs `shi-` diverge at the first mora. |
