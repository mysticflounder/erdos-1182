import Erdos1182.Reduction

/-!
# Failure sets and the contradiction (Lemmas 5, 6, 7 and Section 3), for Erdős problem 1182

The core `H` enters only through the hypothesis `Fail`, which is obtained from Lemma 4 and
display (6).  The error terms `O(γ)` of the informal proof have explicit constants here.
-/

namespace Erdos1182

open SimpleGraph Finset

open Classical in
/-- `A(u)`: the vertices outside `P` that are blue to `u`. -/
noncomputable def bl {W : Type*} [Fintype W] (J : SimpleGraph W) (P : Finset W) (u : W) :
    Finset W := univ.filter fun z => z ∉ P ∧ ¬ J.Adj z u

/-- The graph `E(U, D)`, with threshold `c` (which is `γ n`). -/
noncomputable def FE {W : Type*} [Fintype W] [DecidableEq W] (J : SimpleGraph W) (P U D : Finset W) (c : ℝ) :
    SimpleGraph U where
  Adj u w := u ≠ w ∧ (((bl J P u ∩ bl J P w) \ D).card : ℝ) < c
  symm := ⟨fun u w h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The ordered pairs in `U` that have a common blue neighbour among the `z i`. -/
noncomputable def cov {W : Type*} [DecidableEq W] (J : SimpleGraph W) (U : Finset W) {j : ℕ} (z : Fin j → W) :
    Finset (U × U) :=
  (univ : Finset U).offDiag.filter fun e => ∃ i, ¬ J.Adj (z i) e.1 ∧ ¬ J.Adj (z i) e.2

/-- The outcome of Lemma 4 and display (6): for every target `U ⊆ P` of size at least `h` there is
a set `D` as in (6). -/
def Fail {W : Type*} [DecidableEq W] (J : SimpleGraph W) (P : Finset W) (n ℓ h j : ℕ) (γ : ℝ) : Prop :=
  ∀ U ⊆ P, h ≤ U.card → ∃ D : Finset W, Disjoint D P ∧ D.card + P.card + 1 ≤ ℓ ∧
    ∀ z : Fin j → W, (∀ i, z i ∉ P ∧ z i ∉ D) →
      ((ℓ : ℝ) - (2 / 5 + 5 * γ) * n) * ((cov J U z).card / (univ : Finset U).offDiag.card)
        - γ * n ≤ ℓ - P.card - 1 - D.card

open Classical in
/-- Greedy choice of `j` points: if every element of `M` is hit by at least a proportion `q` of
the points of `T`, then `j` points of `T` miss at most a proportion `(1 - q) ^ j` of `M`. -/
lemma greedy {α β : Type*} (T : Finset α) (hT : T.Nonempty) (R : β → α → Prop) (q : ℝ)
    (hq1 : q ≤ 1) (j : ℕ) : ∀ (M : Finset β),
    (∀ e ∈ M, q * T.card ≤ ((T.filter (R e)).card : ℝ)) →
    ∃ z : Fin j → α, (∀ i, z i ∈ T) ∧
      ((M.filter fun e => ∀ i, ¬ R e (z i)).card : ℝ) ≤ (1 - q) ^ j * M.card := by
  induction j with
  | zero => intro M _; exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    intro M hM
    obtain ⟨t, ht, htM⟩ : ∃ t ∈ T, q * M.card ≤ ((M.filter fun e => R e t).card : ℝ) := by
      refine Finset.exists_le_of_sum_le hT ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : ∑ t ∈ T, ((M.filter fun e => R e t).card : ℝ) =
          ∑ e ∈ M, ((T.filter (R e)).card : ℝ) := by
        simp only [Finset.card_filter]
        push_cast
        exact Finset.sum_comm
      rw [h1]
      have h2 := Finset.sum_le_sum hM
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      linarith
    obtain ⟨z, hz, hz'⟩ := ih (M.filter fun e => ¬ R e t)
      (fun e he => hM e (Finset.mem_filter.mp he).1)
    refine ⟨Fin.cons t z, fun i => Fin.cases ht hz i, ?_⟩
    have h3 : (M.filter fun e => ∀ i, ¬ R e ((Fin.cons t z : Fin (j + 1) → α) i)) =
        (M.filter fun e => ¬ R e t).filter fun e => ∀ i, ¬ R e (z i) := by
      ext e
      simp [Fin.forall_fin_succ, and_assoc]
    rw [h3]
    have h4 : ((M.filter fun e => R e t).card : ℝ) + (M.filter fun e => ¬ R e t).card = M.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := M) (fun e => R e t)
    have h5 : (0 : ℝ) ≤ (1 - q) ^ j := pow_nonneg (by linarith) _
    calc _ ≤ _ := hz'
      _ ≤ (1 - q) ^ j * ((1 - q) * M.card) := mul_le_mul_of_nonneg_left (by linarith) h5
      _ = _ := by ring

/-- Inclusion-exclusion for sets with small pairwise intersections. -/
lemma sets_bound {ι W : Type*} [DecidableEq ι] [DecidableEq W] (X : ι → Finset W) (T : Finset W)
    (a c : ℝ) (hc : 0 ≤ c) (s : Finset ι) (h1 : ∀ i ∈ s, X i ⊆ T)
    (h2 : ∀ i ∈ s, a ≤ (X i).card)
    (h3 : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ((X i ∩ X k).card : ℝ) ≤ c) :
    s.card * a ≤ T.card + (s.card : ℝ) ^ 2 * c := by
  have key : (s.card : ℝ) * a ≤ (s.biUnion X).card + (s.card : ℝ) ^ 2 * c := by
    clear h1
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have ih' := ih (fun k hk => h2 k (mem_insert_of_mem hk))
        (fun k hk l hl => h3 k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
      have e1 := Finset.card_union_add_card_inter (X i) (s.biUnion X)
      have e2 : (((X i) ∩ s.biUnion X).card : ℝ) ≤ s.card * c := by
        rw [Finset.inter_biUnion]
        calc (((s.biUnion fun k => X i ∩ X k).card : ℕ) : ℝ)
            ≤ ((∑ k ∈ s, (X i ∩ X k).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ k ∈ s, c := by
              push_cast
              exact Finset.sum_le_sum fun k hk => h3 i (mem_insert_self _ _) k
                (mem_insert_of_mem hk) (fun e => hi (e ▸ hk))
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have e3 := h2 i (mem_insert_self _ _)
      have e1' : ((X i ∪ s.biUnion X).card : ℝ) + (X i ∩ s.biUnion X).card =
        (X i).card + (s.biUnion X).card := by exact_mod_cast e1
      rw [Finset.card_insert_of_notMem hi, Finset.biUnion_insert]
      push_cast
      have : (0 : ℝ) ≤ s.card * c := by positivity
      nlinarith
  have : ((s.biUnion X).card : ℝ) ≤ T.card := by
    exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr h1)
  linarith

open Classical in
lemma card_adj_pairs {α : Type*} [Fintype α] (E : SimpleGraph α) :
    ((univ : Finset α).offDiag.filter fun e => E.Adj e.1 e.2).card = 2 * E.edgeFinset.card := by
  rw [← E.sum_degrees_eq_twice_card_edges]
  have : ((univ : Finset α).offDiag.filter fun e => E.Adj e.1 e.2) =
      ((univ : Finset α) ×ˢ (univ : Finset α)).filter fun e => E.Adj e.1 e.2 := by
    ext e
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, mem_product]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩
  rw [this, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.card_filter, ← E.card_neighborFinset_eq_degree]
  congr 1
  ext w; simp

/-- The density of a graph on `U`. -/
noncomputable def dens {α : Type*} [Fintype α] (E : SimpleGraph α) : ℝ :=
  2 * (E.edgeSet.ncard : ℝ) / ((Fintype.card α : ℝ) * (Fintype.card α - 1))

lemma card_offDiag_real (α : Type*) [Fintype α] [DecidableEq α] :
    ((univ : Finset α).offDiag.card : ℝ) = (Fintype.card α : ℝ) * (Fintype.card α - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

section Main

variable {n ℓ h j : ℕ} {γ : ℝ} {J : SimpleGraph (Fin (2 * n - 1))}
  {P : Finset (Fin (2 * n - 1))}

/-- Lemma 5, (F1). -/
lemma lemma5 (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 100) (hj : (1 - γ / 2) ^ j ≤ γ) (hh : 2 ≤ h)
    (hn : 1 ≤ n) (hℓn : ℓ ≤ n) (hℓ : (3 / 5 : ℝ) * n ≤ ℓ) (hF : Fail J P n ℓ h j γ)
    (U : Finset (Fin (2 * n - 1))) (hUP : U ⊆ P) (hU : h ≤ U.card) :
    ∃ D : Finset (Fin (2 * n - 1)), Disjoint D P ∧ D.card + P.card + 1 ≤ ℓ ∧
      ((ℓ : ℝ) - 2 / 5 * n) * (1 - dens (FE J P U D (γ * n))) ≤
        ℓ - P.card - D.card + 7 * γ * n := by
  classical
  obtain ⟨D, hDP, hD, hz⟩ := hF U hUP hU
  refine ⟨D, hDP, hD, ?_⟩
  set E := FE J P U D (γ * n) with hE
  set OD : ℝ := ((univ : Finset U).offDiag.card : ℝ) with hOD
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU2 : (2 : ℝ) ≤ U.card := by exact_mod_cast hh.trans hU
  have hODe : OD = (U.card : ℝ) * (U.card - 1) := by
    rw [hOD, card_offDiag_real, Fintype.card_coe]
  have hODpos : 0 < OD := by rw [hODe]; nlinarith
  set M := (univ : Finset U).offDiag.filter fun e => ¬ E.Adj e.1 e.2 with hM
  have hMc : (M.card : ℝ) = OD - 2 * E.edgeSet.ncard := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset U).offDiag)
      (fun e => E.Adj e.1 e.2)
    rw [card_adj_pairs, ← ncard_edge] at h1
    rw [hOD, ← h1]; push_cast; ring
  have hdens : 1 - dens E = M.card / OD := by
    rw [dens, Fintype.card_coe, ← hODe, hMc]
    field_simp
  have hD' : (D.card : ℝ) + P.card + 1 ≤ ℓ := by exact_mod_cast hD
  have hℓn' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓn
  have hγn : 0 < γ * n := by positivity
  rw [hdens]
  have hr0 : 0 ≤ (M.card : ℝ) / OD := by positivity
  have hr1 : (M.card : ℝ) / OD ≤ 1 := by
    rw [div_le_one hODpos, hMc]
    have : (0 : ℝ) ≤ E.edgeSet.ncard := by positivity
    linarith
  rcases M.eq_empty_or_nonempty with hM0 | hMne
  · rw [hM0]; simp; nlinarith
  set T : Finset (Fin (2 * n - 1)) := univ.filter fun z => z ∉ P ∧ z ∉ D with hT
  have hTc : (T.card : ℝ) ≤ 2 * n := by
    have := Finset.card_le_univ T
    rw [Fintype.card_fin] at this
    exact_mod_cast this.trans (Nat.sub_le _ _)
  obtain ⟨R, hRd⟩ : ∃ R : U × U → Fin (2 * n - 1) → Prop,
      ∀ e z, R e z ↔ ¬ J.Adj z e.1 ∧ ¬ J.Adj z e.2 := ⟨_, fun _ _ => Iff.rfl⟩
  have hR : ∀ e ∈ M, γ * n ≤ ((T.filter (R e)).card : ℝ) := by
    intro e he
    rw [hM, mem_filter, mem_offDiag] at he
    have h1 : ¬ (((bl J P e.1 ∩ bl J P e.2) \ D).card : ℝ) < γ * n := fun h => he.2 ⟨he.1.2.2, h⟩
    refine (not_lt.mp h1).trans ?_
    have : (bl J P e.1 ∩ bl J P e.2) \ D ⊆ T.filter (R e) := by
      intro z
      simp only [bl, hT, hRd, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and]
      tauto
    exact_mod_cast Finset.card_le_card this
  have hTne : T.Nonempty := by
    obtain ⟨e, he⟩ := hMne
    have h1 := hR e he
    have h2 : (0 : ℝ) < ((T.filter (R e)).card : ℝ) := by linarith
    have h3 : 0 < (T.filter (R e)).card := by exact_mod_cast h2
    exact (Finset.card_pos.mp h3).mono (filter_subset _ _)
  obtain ⟨z, hzT, hzM⟩ := greedy T hTne R (γ / 2) (by linarith) j M (fun e he => by
    refine le_trans ?_ (hR e he)
    nlinarith)
  have hzz := hz z fun i => (mem_filter.mp (hzT i)).2
  have hcov : (M.card : ℝ) - γ * OD ≤ (cov J U z).card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := M) (fun e => ∀ i, ¬ R e (z i))
    have h2 : (M.filter fun e => ¬ ∀ i, ¬ R e (z i)).card ≤ (cov J U z).card := by
      refine Finset.card_le_card ?_
      intro e he
      rw [mem_filter] at he
      push Not at he
      obtain ⟨he1, i, hi⟩ := he
      exact mem_filter.mpr ⟨(mem_filter.mp he1).1, i, (hRd _ _).mp hi⟩
    have h1' : ((M.filter fun e => ∀ i, ¬ R e (z i)).card : ℝ) +
      (M.filter fun e => ¬ ∀ i, ¬ R e (z i)).card = M.card := by exact_mod_cast h1
    have h2' : ((M.filter fun e => ¬ ∀ i, ¬ R e (z i)).card : ℝ) ≤ (cov J U z).card := by
      exact_mod_cast h2
    have h3 : (M.card : ℝ) ≤ OD := (div_le_one hODpos).mp hr1
    have h4 : (1 - γ / 2) ^ j * (M.card : ℝ) ≤ γ * OD :=
      mul_le_mul hj h3 (by positivity) hγ.le
    linarith
  have hcov' : (M.card : ℝ) / OD - γ ≤ (cov J U z).card / OD := by
    rw [div_sub' hODpos.ne', div_le_div_iff_of_pos_right hODpos]; linarith
  set r := (M.card : ℝ) / OD
  have ha : 0 ≤ (ℓ : ℝ) - (2 / 5 + 5 * γ) * n := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left hcov' ha
  have h6 : ((ℓ : ℝ) - (2 / 5 + 5 * γ) * n) * γ ≤ γ * n := by
    rw [mul_comm]; refine mul_le_mul_of_nonneg_left ?_ hγ.le; nlinarith
  have h7 : γ * n * r ≤ γ * n := mul_le_of_le_one_right hγn.le hr1
  nlinarith

variable (hJ : J.CliqueFree 3) (hPi : J.IsIndepSet (P : Set (Fin (2 * n - 1))))
  (hPc : P.card = J.indepNum)

include hJ hPc in
lemma deg_le [DecidableRel J.Adj] (z : Fin (2 * n - 1)) : (J.neighborFinset z).card ≤ P.card := by
  rw [hPc]
  refine IsIndepSet.card_le_indepNum ?_
  rw [coe_neighborFinset]; exact isIndepSet_neighborSet_of_triangleFree J hJ z

include hJ hPc in
/-- Display (5). -/
lemma bl_card (u : Fin (2 * n - 1)) : 2 * n ≤ (bl J P u).card + 2 * P.card + 1 := by
  classical
  have h1 : (univ : Finset (Fin (2 * n - 1))) ⊆ bl J P u ∪ (P ∪ J.neighborFinset u) := by
    intro z _
    simp only [bl, mem_union, mem_filter, mem_univ, true_and, mem_neighborFinset, J.adj_comm u z]
    tauto
  have h2 := Finset.card_le_card h1
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.card_union_le (bl J P u) (P ∪ J.neighborFinset u)
  have h4 := Finset.card_union_le P (J.neighborFinset u)
  have h5 := deg_le hJ hPc u
  omega

include hJ hPc in
/-- Lemma 6. -/
lemma lemma6 (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 10000) (hj : 0 < j) (hn : 1 ≤ γ * n) (hℓn : ℓ ≤ n)
    (hℓ : (2 / 3 : ℝ) * n ≤ ℓ) (hF : Fail J P n ℓ h j γ) (hh : h ≤ P.card)
    (hp : (1 / 2 : ℝ) * n ≤ P.card) : (1 / 20 : ℝ) * n ≤ ℓ - P.card := by
  classical
  obtain ⟨D, hDP, hD, hz⟩ := hF P subset_rfl hh
  have hn1 : (10000 : ℝ) ≤ n := by nlinarith
  set Z : Finset (Fin (2 * n - 1)) :=
    univ.filter fun z => P.card < 2 * (P.filter fun u => J.Adj z u).card with hZ
  have hZi : J.IsIndepSet (Z : Set (Fin (2 * n - 1))) := by
    intro x hx y hy _ hxy
    rw [mem_coe, hZ, mem_filter] at hx hy
    have h1 := Finset.card_union_add_card_inter (P.filter fun u => J.Adj x u)
      (P.filter fun u => J.Adj y u)
    have h2 : (P.filter (fun u => J.Adj x u) ∪ P.filter fun u => J.Adj y u).card ≤ P.card :=
      Finset.card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    obtain ⟨u, hu⟩ : (P.filter (fun u => J.Adj x u) ∩ P.filter fun u => J.Adj y u).Nonempty :=
      Finset.card_pos.mp (by omega)
    rw [mem_inter, mem_filter, mem_filter] at hu
    exact hJ _ (is3Clique_iff.mpr ⟨x, y, u, hxy, hu.1.2, hu.2.2, rfl⟩)
  have hZc : Z.card ≤ P.card := hPc ▸ IsIndepSet.card_le_indepNum hZi
  obtain ⟨z, hzz⟩ : ∃ z, z ∉ P ∪ (D ∪ Z) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_union_le P (D ∪ Z)
    have h2 := Finset.card_union_le D Z
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h1
    omega
  simp only [mem_union, not_or] at hzz
  have h1 := hz (fun _ => z) fun _ => ⟨hzz.1, hzz.2.1⟩
  have hzZ := hzz.2.2
  rw [hZ, mem_filter] at hzZ
  simp only [mem_univ, true_and, not_lt] at hzZ
  set Q : Finset P := univ.filter fun u => ¬ J.Adj z u with hQ
  have hQc : P.card ≤ 2 * Q.card := by
    have e1 : Q.card = (P.filter fun u => ¬ J.Adj z u).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext u; simp [hQ, and_comm]
    have e2 := Finset.card_filter_add_card_filter_not (s := P) (fun u => J.Adj z u)
    omega
  have hcov : Q.offDiag.card ≤ (cov J P (fun _ : Fin j => z)).card := by
    refine Finset.card_le_card ?_
    intro e he
    simp only [hQ, mem_offDiag, mem_filter, mem_univ, true_and] at he
    simp only [cov, mem_filter, mem_offDiag, mem_univ, true_and]
    exact ⟨he.2.2, ⟨0, hj⟩, he.1, he.2.1⟩
  have hcov' : (Q.card : ℝ) * (Q.card - 1) ≤ (cov J P (fun _ : Fin j => z)).card := by
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr hcov)
    rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  rw [card_offDiag_real, Fintype.card_coe] at h1
  have hQ' : (P.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hQc
  have hD' : (0 : ℝ) ≤ D.card := by positivity
  set p : ℝ := (P.card : ℝ)
  set q : ℝ := (Q.card : ℝ)
  have hppos : 0 < p * (p - 1) := by nlinarith
  have hfrac : (24 / 100 : ℝ) ≤ (cov J P (fun _ : Fin j => z)).card / (p * (p - 1)) := by
    rw [le_div_iff₀ hppos]
    have : p / 2 * (p / 2 - 1) ≤ q * (q - 1) := by nlinarith
    nlinarith
  have ha : (26 / 100 : ℝ) * n ≤ (ℓ : ℝ) - (2 / 5 + 5 * γ) * n := by nlinarith
  have := mul_le_mul ha hfrac (by norm_num) (by nlinarith)
  nlinarith

include hJ hPc in
/-- Lemma 5, (F3), for a clique of `E(U, D)`. -/
lemma F3 (hn : 1 ≤ n) (hγ : 0 < γ) {U D : Finset (Fin (2 * n - 1))} (hDP : Disjoint D P)
    (s : Finset U) (hs : (FE J P U D (γ * n)).IsClique (s : Set U)) :
    (s.card : ℝ) * (2 * n - 1 - 2 * P.card - D.card) ≤
      2 * n - 1 - P.card - D.card + (s.card : ℝ) ^ 2 * (γ * n) := by
  classical
  have h := sets_bound (fun u : U => bl J P u \ D) (univ \ (P ∪ D))
    (2 * n - 1 - 2 * P.card - D.card) (γ * n) (by positivity) s ?_ ?_ ?_
  · refine h.trans (le_of_eq ?_)
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_union_of_disjoint hDP.symm,
      Nat.cast_sub, Finset.card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
    · push_cast; ring
    · rw [← Finset.card_union_of_disjoint hDP.symm]; exact Finset.card_le_univ _
  · intro u _ z
    simp only [bl, mem_sdiff, mem_filter, mem_univ, true_and, mem_union]
    tauto
  · intro u _
    have h1 := bl_card hJ hPc (u : Fin (2 * n - 1))
    have h2 := Finset.le_card_sdiff D (bl J P u)
    have h3 : 2 * n ≤ (bl J P (u : Fin (2 * n - 1)) \ D).card + D.card + 2 * P.card + 1 := by omega
    have h3' : (2 * n : ℝ) ≤ (bl J P (u : Fin (2 * n - 1)) \ D).card + D.card + 2 * P.card + 1 := by
      exact_mod_cast h3
    linarith
  · intro u hu w hw hne
    have := (hs hu hw hne).2
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) this.le
    intro z; simp only [mem_inter, mem_sdiff]; tauto

end Main

end Erdos1182
