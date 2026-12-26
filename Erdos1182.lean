import Mathlib
import Erdos1182.Core

/-!
# Erdős problem 1182: connected graphs with at most `(6/5 + c) n` edges are `K₃`-good

For a connected graph `G` on `n ≥ 1` vertices one has `R(K₃, G) ≥ 2n - 1`; `G` is *good* when
equality holds.  `F(n)` is the largest `q` such that every connected graph with `n` vertices
and at most `q` edges is good.

**Theorem** (`Erdos1182.main`).  There are absolute constants `c > 0` and `n₀` such that every
connected graph with `n ≥ n₀` vertices and at most `(6/5 + c) n` edges is good.
Hence (`Erdos1182.floor_le_F`) `F(n) ≥ ⌊(6/5 + c) n⌋` for `n ≥ n₀`.

This is a lower bound for the constant in `F(n) = Θ(n)`, not a resolution of the problem.

The statement has no external hypothesis, and the proof is complete in this file and the files
`Erdos1182/*.lean` that it imports.  The informal proof uses three
standard theorems.  Turán's theorem is in mathlib
(`SimpleGraph.CliqueFree.card_edgeFinset_le`); the use of König's theorem follows from Hall's
theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`); the Azuma-Hoeffding bound for a
random injection is proved directly in `Erdos1182/Placement.lean`.

"Step" refers to the sections of the informal proof `proof.md`.  The lemmas of Step 3 (Lemmas 5,
6, 7 and the contradiction) are in `Erdos1182/Failure.lean`, `Contradiction.lean` and
`Core.lean`, with explicit constants in place of `O(γ)`.
-/

namespace Erdos1182

open SimpleGraph

/-! ## Definitions -/

/-- `N → (K₃, G)`: for every red/blue colouring of the edges of the complete graph on `N`
vertices, with red graph `J` and blue graph `Jᶜ`, there is a red triangle or a blue copy of `G`
(not necessarily induced). -/
def ArrowsK3 {V : Type*} (N : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ J : SimpleGraph (Fin N), J.CliqueFree 3 → G.IsContained Jᶜ

/-- The Ramsey number `R(K₃, G)`: the least `N` with `N → (K₃, G)`. -/
noncomputable def ramseyK3 {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {N : ℕ | ArrowsK3 N G}

/-- A graph `G` on `n` vertices is *good* if `R(K₃, G) = 2n - 1`.  (For `n ≥ 1` the right side is
positive, so the convention `sInf ∅ = 0` cannot make this true by accident.) -/
def IsGood {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ramseyK3 G = 2 * Fintype.card V - 1

/-- `F(n)`: the largest `q` such that every connected graph with `n` vertices and at most `q`
edges is good.  The bound `q ≤ n.choose 2`, the largest possible number of edges, only matters
when every connected graph on `n` vertices is good (for example `n = 2`, where `F(2) = 1`):
there the set would otherwise be unbounded. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsGood G}

/-! ## The lower bound `R(K₃, G) ≥ 2n - 1` -/

/-- Quoted in "Statement" of proof.md: if `G` is connected on `n` vertices and `N → (K₃, G)`,
then `N ≥ 2n - 1`.  The red graph is complete bipartite with parts of size at most `n - 1`. -/
lemma le_of_arrowsK3 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {N : ℕ}
    (hN : ArrowsK3 N G) : 2 * Fintype.card V - 1 ≤ N := by
  classical
  by_contra hlt
  push Not at hlt
  set n := Fintype.card V with hn
  let side : Fin N → Bool := fun x => decide (x.val < n - 1)
  let J : SimpleGraph (Fin N) :=
    { Adj := fun x y => side x ≠ side y
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hJ : J.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    change side a ≠ side b at hab
    change side a ≠ side c at hac
    change side b ≠ side c at hbc
    revert hab hac hbc
    cases side a <;> cases side b <;> cases side c <;> simp
  obtain ⟨f⟩ := hN J hJ
  have hadj : ∀ u v, G.Adj u v → side (f u) = side (f v) := by
    intro u v h
    have h' := f.toHom.map_adj h
    by_contra hne
    exact ((compl_adj _ _ _).mp h').2 hne
  have hconst : ∀ u v, side (f u) = side (f v) := by
    intro u v
    obtain ⟨w⟩ := hG.preconnected u v
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  obtain ⟨v₀⟩ := hG.nonempty
  have hinj : Function.Injective f := f.injective
  have hpos : 0 < n := Fintype.card_pos_iff.mpr ⟨v₀⟩
  by_cases h0 : (f v₀).val < n - 1
  · have hlt' : ∀ v, (f v).val < n - 1 := by
      intro v
      have := hconst v₀ v
      simpa [side, h0] using this
    have := Fintype.card_le_of_injective (fun v => (⟨(f v).val, hlt' v⟩ : Fin (n - 1)))
      (fun a b hab => hinj (Fin.ext (by simpa using hab)))
    simp only [Fintype.card_fin] at this
    omega
  · have hge : ∀ v, n - 1 ≤ (f v).val := by
      intro v
      have := hconst v₀ v
      simpa [side, h0] using this
    have := Fintype.card_le_of_injective
      (fun v => (⟨(f v).val - (n - 1), by have := hge v; have := (f v).isLt; omega⟩ :
        Fin (n - 1)))
      (fun a b hab => hinj (Fin.ext (by
        have h1 := hge a
        have h2 := hge b
        have h3 : (f a).val - (n - 1) = (f b).val - (n - 1) := by simpa using hab
        omega)))
    simp only [Fintype.card_fin] at this
    omega

/-- A connected graph `G` on `n` vertices is good as soon as `2n - 1 → (K₃, G)`. -/
lemma isGood_of_arrowsK3 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    (h : ArrowsK3 (2 * Fintype.card V - 1) G) : IsGood G :=
  le_antisymm (Nat.sInf_le h) (le_of_arrowsK3 hG (Nat.sInf_mem (s := {N | ArrowsK3 N G}) ⟨_, h⟩))

/-! ## Step 1: reduction to a core -/

/-- Lemma 1(a) of proof.md: a vertex `x` of degree one can be put back. -/
lemma lemma1a {V : Type*} [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (x : V) (hx : (G.neighborSet x).ncard = 1)
    (h : (G.induce {x}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  exact lemma1a_aux hV G J hJ x hx h

/-- Lemma 1(b) of proof.md: a suspended path `u v₁ v₂ w` of length three can be shortened to
`u v₂ w`.  The shortened graph is `G + u v₂ - v₁`. -/
lemma lemma1b {V : Type*} [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (u v₁ v₂ w : V) (huw : u ≠ w) (huv : u ≠ v₂) (hvw : v₁ ≠ w)
    (h₁ : G.neighborSet v₁ = {u, v₂}) (h₂ : G.neighborSet v₂ = {v₁, w})
    (h : ((G ⊔ SimpleGraph.edge u v₂).induce {v₁}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  exact lemma1b_aux hV G J hJ u v₁ v₂ w huw huv hvw h₁ h₂ h

/-- Lemma 1(c) of proof.md: a pendant triangle `u a b` can be put back if `G` has at least four
vertices. -/
lemma lemma1c {V : Type*} [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (hV4 : 4 ≤ Fintype.card V)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (u a b : V) (ha : G.neighborSet a = {u, b}) (hb : G.neighborSet b = {u, a})
    (h : (G.induce {a, b}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  exact lemma1c_aux hV hV4 G J hJ u a b ha hb h

/-- The properties of the last graph `H` of the reduction (end of Section 1 of proof.md):
connected, excess `k ≥ 1`, minimum degree at least two, and the set `S` of the vertices of
degree two is independent. -/
structure IsCore {ℓ : ℕ} (H : SimpleGraph (Fin ℓ)) : Prop where
  connected : H.Connected
  one_le_excess : ℓ + 1 ≤ H.edgeSet.ncard
  two_le_degree : ∀ v, 2 ≤ (H.neighborSet v).ncard
  indep : H.IsIndepSet {v | (H.neighborSet v).ncard = 2}

/-- Section 1 of proof.md, "Apply (a), (b), (c) to `G` as long as possible": a connected graph
that does not embed yields a core that does not embed, with at most `n` vertices and with excess
(edges minus vertices) at most that of `G`. -/
lemma exists_core {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3) (hGJ : ¬ G.IsContained Jᶜ) :
    ∃ (ℓ : ℕ) (H : SimpleGraph (Fin ℓ)), ℓ ≤ n ∧ IsCore H ∧ ¬ H.IsContained Jᶜ ∧
      H.edgeSet.ncard + n ≤ G.edgeSet.ncard + ℓ := by
  obtain ⟨ℓ, H, h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩ := exists_core_aux hn G hG J hJ hGJ
  exact ⟨ℓ, H, h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩

/-- Lemma 2 of proof.md: a graph with `m` vertices and `q` edges embeds in the complement of every
triangle-free graph with at least `m + 2q` vertices. -/
lemma lemma2 {V W : Type*} [Fintype V] [Fintype W] (M : SimpleGraph V) (J : SimpleGraph W)
    (hJ : J.CliqueFree 3)
    (h : Fintype.card V + 2 * M.edgeSet.ncard ≤ Fintype.card W) : M.IsContained Jᶜ := by
  exact lemma2_aux J hJ _ V M rfl h

/-- Lemma 3 of proof.md: `2p ≥ 2n - ℓ`, where `p` is the independence number of `J`.  The
hypothesis `hk` is `8k ≤ 2n - 1` for the excess `k = e(H) - ℓ`. -/
lemma lemma3 {n ℓ : ℕ} (hℓ : ℓ ≤ n) (H : SimpleGraph (Fin ℓ)) (hH : IsCore H)
    (hk : 8 * (H.edgeSet.ncard - ℓ) ≤ 2 * n - 1)
    (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3) (hHJ : ¬ H.IsContained Jᶜ) :
    2 * n ≤ 2 * J.indepNum + ℓ := by
  have := lemma3_aux (V := Fin ℓ) (n := n) (by simpa using hℓ) H hH.two_le_degree hH.indep
    (by simpa using hH.one_le_excess) (by simpa using hk) J hJ hHJ
  simpa using this

/-! ## Step 2: embeddings with `B` in `P`, and failure sets -/

open Classical in
/-- Display (6) of proof.md (König's theorem).  `S` is an independent set of `H`, `P` an
independent set of `J`, and `φ` places the vertices outside `S` injectively in `P`.  If `H` does
not embed, there is a set `D` outside `P` such that, with `t = ℓ - |P|`, at most `t - 1 - |D|`
vertices `v ∈ S` have a common blue neighbour of the `φ`-images of their neighbours that lies
outside `P` and outside `D`. -/
lemma display6 {ℓ : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph (Fin ℓ)) (J : SimpleGraph W)
    (hHJ : ¬ H.IsContained Jᶜ) (S : Finset (Fin ℓ)) (hS : H.IsIndepSet (S : Set (Fin ℓ)))
    (P : Finset W) (hP : J.IsIndepSet (P : Set W))
    (φ : Fin ℓ → W) (hφP : ∀ b ∉ S, φ b ∈ P) (hφ : Set.InjOn φ {b | b ∉ S}) :
    ∃ D : Finset W, Disjoint D P ∧
      D.card + (S.filter fun v =>
        ∃ z, z ∉ P ∧ z ∉ D ∧ ∀ b, H.Adj v b → ¬ J.Adj z (φ b)).card + P.card + 1 ≤ ℓ := by
  have := display6_aux H J hHJ S hS P hP φ hφP hφ
  rw [Fintype.card_fin] at this
  convert this

open Classical in
/-- Lemma 4 of proof.md (random placement).  `B` is the set to be placed, `U` the target,
`S'` indexes the pairs `{x v, y v}` of elements of `B`, each element of `B` lies in at most `K`
of these pairs, and `A u ⊆ O` are arbitrary sets.  The quotient is the proportion `g(z)` of the
pairs `{u, w}` in `U` for which some `z i` lies in `A u ∩ A w` (counted as ordered pairs). -/
lemma lemma4 (γ : ℝ) (hγ : 0 < γ) (K j : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (B U S' O : Type) [Fintype B] [Fintype U] [Fintype S'] [Fintype O],
      Fintype.card B ≤ n → Fintype.card B ≤ Fintype.card U → Fintype.card O ≤ 2 * n →
      ∀ x y : S' → B, (∀ v, x v ≠ y v) →
      (∀ b, (Finset.univ.filter fun v => x v = b ∨ y v = b).card ≤ K) →
      ∀ A : U → Finset O,
      ∃ φ : B → U, Function.Injective φ ∧ ∀ z : Fin j → O,
        (Fintype.card S' : ℝ) *
            (((Finset.univ : Finset U).offDiag.filter
                fun e => ∃ i, z i ∈ A e.1 ∩ A e.2).card /
              ((Finset.univ : Finset U).offDiag.card : ℝ)) - γ * n
          ≤ ((Finset.univ.filter fun v => ∃ i, z i ∈ A (φ (x v)) ∩ A (φ (y v))).card : ℝ) := by
  exact lemma4_aux γ hγ K j

/-! ## Step 3: the contradiction -/

/-- Sections 2 (Lemmas 5, 6, 7) and 3 of proof.md: for some absolute `γ > 0` and all large `n`,
every core with `ℓ ≤ n` vertices and excess at most `(1/5 + γ) n` embeds in the complement of
every triangle-free graph on `2n - 1` vertices. -/
lemma core_embeds :
    ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ℓ : ℕ) (H : SimpleGraph (Fin ℓ)), ℓ ≤ n →
      IsCore H → (H.edgeSet.ncard : ℝ) ≤ ℓ + (1 / 5 + γ) * n →
      ∀ J : SimpleGraph (Fin (2 * n - 1)), J.CliqueFree 3 → H.IsContained Jᶜ := by
  obtain ⟨γ, hγ, n₀, h⟩ := core_embeds_aux
  exact ⟨γ, hγ, n₀, fun n hn ℓ H hℓ hH he J hJ =>
    h n hn ℓ H hℓ hH.one_le_excess hH.two_le_degree hH.indep he J hJ⟩

/-! ## The theorem -/

/-- **Theorem.**  There are absolute constants `c > 0` and `n₀` such that every connected graph
with `n ≥ n₀` vertices and at most `(6/5 + c) n` edges satisfies `R(K₃, G) = 2n - 1`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      G.Connected → (G.edgeSet.ncard : ℝ) ≤ (6 / 5 + c) * n → IsGood G := by
  obtain ⟨γ, hγ, n₀, h⟩ := core_embeds
  refine ⟨γ, hγ, max n₀ 4, fun n hn G hG he => isGood_of_arrowsK3 hG ?_⟩
  rw [Fintype.card_fin]
  intro J hJ
  by_contra hGJ
  obtain ⟨ℓ, H, hℓ, hH, hHJ, hex⟩ := exists_core (le_of_max_le_right hn) G hG J hJ hGJ
  refine hHJ (h n (le_of_max_le_left hn) ℓ H hℓ hH ?_ J hJ)
  have hex' : (H.edgeSet.ncard : ℝ) + n ≤ G.edgeSet.ncard + ℓ := by exact_mod_cast hex
  linarith

/-- **Corollary.**  `F(n) ≥ ⌊(6/5 + c) n⌋` for an absolute constant `c > 0` and all large `n`. -/
theorem floor_le_F :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ⌊(6 / 5 + c) * (n : ℝ)⌋₊ ≤ F n := by
  obtain ⟨c, hc, n₀, h⟩ := main
  refine ⟨c, hc, max n₀ (⌈2 * (6 / 5 + c) + 1⌉₊), fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_of_max_le_left hn
  have hn₁ : 2 * (6 / 5 + c) + 1 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have h0 : (0 : ℝ) ≤ (6 / 5 + c) * n := by positivity
  refine le_csSup ⟨n.choose 2, fun q hq => hq.1⟩ ⟨?_, fun G hG he => h n hn₀ G hG ?_⟩
  · have : (⌊(6 / 5 + c) * (n : ℝ)⌋₊ : ℝ) ≤ (n.choose 2 : ℕ) := by
      rw [Nat.cast_choose_two]
      refine (Nat.floor_le h0).trans ?_
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  · exact (Nat.cast_le.mpr he).trans (Nat.floor_le h0)

end Erdos1182
