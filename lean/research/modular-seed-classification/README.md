# Modular seeds for Gliński’s hexagonal queens

A toroidal seed of width m uses every residue exactly once along each of the six queen axes. Lean verifies that such a seed exists exactly when m is coprime to 30. Necessity uses the first, second and fourth power sums of complete residue systems. For sufficiency, the coordinate functions are a, 2a and −3a modulo m.

A centered seed also lies inside the ordinary hexagonal board and has integer coordinate sum zero. Its width must therefore be coprime to 30. A centered seed of side k composes with a full placement of side n to give one of side (2k−1)(n−1)+k. If both inputs are centered seeds, the output is a centered seed of the product width. At side four the construction specializes to the seven-cell seed and sevenfold composition verified in the original discussion. Kotesovec’s existence question on ordinary boards of all sides at least twelve remains open. [Original seven-cell seed and discussion](https://github.com/lean4human/L4H-20261223-044336-3581-KotesovecGlinskiQueensExistence/issues/2) · [Kotesovec, OEIS A309746](https://oeis.org/A309746)

## Replay

Run from the repository root with the pinned dependencies prepared in `lean/environment`. The replay uses Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
set -e
scratch=$(mktemp -d)
cp lean/targets/proposition/Target.lean "$scratch/"
cp lean/research/modular-seed-classification/*.lean "$scratch/"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export LEAN_PATH="$scratch:$(cd lean/environment && lake env printenv LEAN_PATH)"
cd "$scratch"
for module in Target ModularSeed CenteredSeed SeedComposition; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
```

The axioms reported for the audited declarations are `propext`, `Classical.choice` and `Quot.sound`.
