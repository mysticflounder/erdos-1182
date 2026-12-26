# comparator/: how to check the claim

This directory lets a reader check the Lean result without trusting the project's own definitions.
It is set up for [leanprover/comparator](https://github.com/leanprover/comparator). It answers one
question: are the stated theorems proved, exactly as stated? It says nothing about novelty.

There is one group, [`Headline/`](Headline/).

| File | Purpose |
|---|---|
| `Challenge.lean` | imports Mathlib only; all definitions and the headline theorems, with `sorry` as proofs |
| `Solution.lean` | imports the project; the same definitions and statements, with proofs |
| `config.json` | the comparator configuration: modules, theorem names, permitted axioms |
| `axiom-audit.lean` | one `#print axioms` line per headline theorem |
| `formalization.yaml` | metadata: sources, scope, how it was produced, review status |

To know what is claimed, read `Challenge.lean`.

| Name | Project theorem | Statement |
|---|---|---|
| `Headline.main` | `Erdos1182.main` | for some `c > 0` and all large `n`, every connected graph with `n` vertices and at most `(6/5 + c) n` edges has `R(K₃, G) = 2n - 1` |
| `Headline.floor_le_F` | `Erdos1182.floor_le_F` | `F(n) ≥ ⌊(6/5 + c) n⌋` for some `c > 0` and all large `n` |

Both modules use the namespace `Headline`, because the comparator looks up each name in both. The
definitions `ArrowsK3`, `ramseyK3`, `IsGood` and `F` are restated in both files with the same bodies
as in `Erdos1182.lean`; the comparator compares them too.

## Quick check

From the repository root (needs `lake` and `jq`):

```bash
lake exe cache get                  # mathlib build cache
comparator/check-conformance.sh     # builds the group and audits the axioms
```

This does not compare the two modules. The next step does.

## Full comparator run

The comparator exports both modules with `lean4export`, checks that definitions and statements agree
and that only `propext`, `Quot.sound` and `Classical.choice` are used, and rechecks the proofs with
the [nanoda](https://github.com/ammkrn/nanoda_lib) kernel and with the Lean kernel. A successful run
ends with `Your solution is okay!`.

leanprover/comparator has no tag for Lean v4.37. We build commit
`865edc14486c3388e9225daa971da8e157488c3e` with the toolchain of this repository. One line of its
dependency `lean4export` must be changed: `Export/Parse.lean` calls `Json.Parser.anyCore.run`, which
Lean v4.37.0 no longer has, and `Json.parse` takes its place. The change affects only how a line of
the export file is parsed as JSON. Do not run `lake update` there.

```bash
REPO="$PWD"                         # root of this repository
TOOLS="$(mktemp -d)"

git clone https://github.com/leanprover/comparator "$TOOLS/cmp"
cd "$TOOLS/cmp"
git checkout 865edc14486c3388e9225daa971da8e157488c3e
cp "$REPO/lean-toolchain" lean-toolchain
lake build                          # fetches lean4export, then fails in Export/Parse.lean
sed -i.bak 's/Json\.Parser\.anyCore\.run line/Json.parse line/' \
  .lake/packages/lean4export/Export/Parse.lean
lake build comparator lean4export

git clone https://github.com/ammkrn/nanoda_lib "$TOOLS/nanoda"
cd "$TOOLS/nanoda"
git checkout 7aa17cf6d5aca6a298db935f5a317076db2d1e25
cargo build --release

cd "$REPO"
lake build Erdos1182 Headline
COMPARATOR_LANDRUN="$TOOLS/cmp/scripts/fake-landrun.sh" \
COMPARATOR_LEAN4EXPORT="$TOOLS/cmp/.lake/packages/lean4export/.lake/build/bin/lean4export" \
COMPARATOR_NANODA="$TOOLS/nanoda/target/release/nanoda_bin" \
  lake env "$TOOLS/cmp/.lake/build/bin/comparator" comparator/Headline/config.json
```

`fake-landrun.sh` is the comparator's stand-in for systems without the Linux sandbox
[landrun](https://github.com/Zouuup/landrun), such as macOS. It gives no isolation. On Linux use the
real `landrun`, as [the workflow](../.github/workflows/comparator.yml) does.

Local run on 2026-12-26 (macOS, `fake-landrun.sh`), last lines:

```text
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running Lean default kernel on solution.
Lean default kernel accepts the solution
Your solution is okay!
```

(One warning line from `fake-landrun.sh`, with local paths, is left out.) The workflow has not been
run yet at the time of writing.
