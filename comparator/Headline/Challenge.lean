/-
Copyright (c) 2026 mysticflounder. Released under the MIT license; see the file LICENSE.
Authors: mysticflounder
-/
import Mathlib

/-!
# Erdős problem 1182: comparator challenge module

This file imports Mathlib only. It restates every definition that the headline theorems need and
states the theorems with `sorry`. To see what is claimed, read this file; no project definition has
to be trusted. `Solution.lean` in this directory proves the same statements, and leanprover/comparator
checks that definitions and statements agree in the two modules.
-/

namespace Headline

/-- `N → (K₃, G)`: every triangle-free graph `J` on `N` vertices (the red graph) has a copy of `G`,
not necessarily induced, in its complement (the blue graph). -/
def ArrowsK3 {V : Type*} (N : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ J : SimpleGraph (Fin N), J.CliqueFree 3 → G.IsContained Jᶜ

/-- The Ramsey number `R(K₃, G)`: the least `N` with `N → (K₃, G)`. The value would be `0` if no
such `N` existed (`sInf ∅ = 0`). -/
noncomputable def ramseyK3 {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {N : ℕ | ArrowsK3 N G}

/-- `G` on `n` vertices is good if `R(K₃, G) = 2n - 1`. For `n ≥ 1` the right side is positive, so
the convention `sInf ∅ = 0` cannot make this true. -/
def IsGood {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ramseyK3 G = 2 * Fintype.card V - 1

/-- `F(n)`: the largest `q ≤ n.choose 2` such that every connected graph with `n` vertices and at
most `q` edges is good. The cap `n.choose 2` is the largest possible number of edges; without it
the set would be unbounded when every connected graph on `n` vertices is good. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsGood G}

/-- There are absolute constants `c > 0` and `n₀` such that every connected graph with `n ≥ n₀`
vertices and at most `(6/5 + c) n` edges satisfies `R(K₃, G) = 2n - 1`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      G.Connected → (G.edgeSet.ncard : ℝ) ≤ (6 / 5 + c) * n → IsGood G :=
  sorry

/-- `F(n) ≥ ⌊(6/5 + c) n⌋` for an absolute constant `c > 0` and all large `n`. -/
theorem floor_le_F :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ⌊(6 / 5 + c) * (n : ℝ)⌋₊ ≤ F n :=
  sorry

end Headline
