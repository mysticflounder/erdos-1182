import Headline.Solution

/-
Axiom audit. Prints the axioms of every theorem listed in `config.json`. Each report must be a
subset of {propext, Classical.choice, Quot.sound}: no `sorryAx`, no custom axiom and no
`Lean.ofReduceBool`.

Run after `lake build Headline`: lake env lean comparator/Headline/axiom-audit.lean
-/

#print axioms Headline.main
#print axioms Headline.floor_le_F
