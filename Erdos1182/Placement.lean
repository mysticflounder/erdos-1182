import Mathlib

/-!
# Lemma 4 (random placement) for Erdős problem 1182

A uniformly random injection `Fin h ↪ U` is analysed by finite averages: the exponential moment
bound is proved by induction on `h`, revealing the values one at a time.
-/

namespace Erdos1182

open Finset

/-- One step: values with pairwise differences at most `c` and mean `μ`. -/
lemma mgf_step {ι : Type*} [Fintype ι] (X : ι → ℝ) (c μ t : ℝ) (hc : 0 < c)
    (hX : ∀ i k, |X i - X k| ≤ c) (hμ : ∑ i, X i = Fintype.card ι * μ) :
    ∑ i, Real.exp (t * (X i - μ)) ≤ Fintype.card ι * Real.exp (t ^ 2 * c ^ 2 / 2) := by
  have hdev : ∀ i, |X i - μ| ≤ c := by
    intro i
    have : Nonempty ι := ⟨i⟩
    have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have h1 : (Fintype.card ι : ℝ) * (X i - μ) = ∑ k, (X i - X k) := by
      rw [Finset.sum_sub_distrib, hμ, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
    have h2 : |(Fintype.card ι : ℝ) * (X i - μ)| ≤ Fintype.card ι * c := by
      rw [h1]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hX i k).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rw [abs_mul, abs_of_pos hN] at h2
    exact le_of_mul_le_mul_left h2 hN
  have h1 : ∀ i, Real.exp (t * (X i - μ)) ≤
      Real.cosh (t * c) + (X i - μ) / c * Real.sinh (t * c) := by
    intro i
    have := Real.exp_mul_le_cosh_add_mul_sinh (t := (X i - μ) / c)
      (by rw [abs_div, abs_of_pos hc, div_le_one hc]; exact hdev i) (t * c)
    refine le_trans (le_of_eq ?_) this
    congr 1; field_simp
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, hμ]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, sub_self, zero_div, zero_mul,
    add_zero]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have := Real.cosh_le_exp_half_sq (t * c)
  rwa [mul_pow] at this

/-- Appending a value outside the range. -/
def snocEmb {h : ℕ} {U : Type*} (e : Fin h ↪ U) (i : {i // i ∉ Set.range e}) : Fin (h + 1) ↪ U :=
  ⟨Fin.snoc (α := fun _ => U) e i.1, Fin.snoc_injective_iff.mpr ⟨e.injective, i.2⟩⟩

noncomputable def snocEquiv (h : ℕ) (U : Type*) :
    (Σ e : Fin h ↪ U, {i // i ∉ Set.range e}) ≃ (Fin (h + 1) ↪ U) := by
  refine Equiv.ofBijective (fun p => snocEmb p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨e, i, hi⟩ ⟨e', i', hi'⟩ hee
    have h0 : ∀ k, (snocEmb e ⟨i, hi⟩) k = (snocEmb e' ⟨i', hi'⟩) k := fun k => by
      simp only at hee; rw [hee]
    have h1 : e = e' := by
      ext k
      have := h0 k.castSucc
      simpa [snocEmb] using this
    subst h1
    have h2 : i = i' := by simpa [snocEmb] using h0 (Fin.last h)
    subst h2; rfl
  · intro φ
    refine ⟨⟨Fin.castSuccEmb.trans φ, φ (Fin.last h), ?_⟩, ?_⟩
    · rintro ⟨k, hk⟩
      exact (Fin.castSucc_lt_last k).ne (φ.injective hk)
    · ext k
      refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [snocEmb]

open Classical in
/-- The exponential moment of a function of a random injection that changes by at most `c` when
two values of the target are exchanged. -/
lemma mgf_embedding {U : Type*} [Fintype U] (c t : ℝ) (hc : 0 < c) (h : ℕ) :
    ∀ (F : (Fin h ↪ U) → ℝ) (μ : ℝ),
    (∀ φ u w, |F φ - F (φ.trans (Equiv.swap u w).toEmbedding)| ≤ c) →
    ∑ φ, F φ = Fintype.card (Fin h ↪ U) * μ →
    ∑ φ, Real.exp (t * (F φ - μ)) ≤
      Fintype.card (Fin h ↪ U) * Real.exp (t ^ 2 * c ^ 2 / 2 * h) := by
  induction h with
  | zero =>
    intro F μ _ hμ
    have : ∑ φ : Fin 0 ↪ U, F φ = F default := by simp
    rw [this] at hμ
    simp at hμ
    simp [hμ]
  | succ h ih =>
    intro F μ hF hμ
    set k : ℕ := Fintype.card U - h with hk
    have hfib : ∀ e : Fin h ↪ U, Fintype.card {i // i ∉ Set.range e} = k := by
      intro e
      rw [Fintype.card_subtype_compl, hk]
      congr 1
      have := Set.card_range_of_injective e.injective
      rw [Fintype.card_fin] at this
      convert this
    have hcard : (Fintype.card (Fin (h + 1) ↪ U) : ℝ) = Fintype.card (Fin h ↪ U) * k := by
      rw [← Fintype.card_congr (snocEquiv h U), Fintype.card_sigma]
      simp only [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ]
      push_cast; ring
    rw [← (snocEquiv h U).sum_comp, Fintype.sum_sigma] at hμ ⊢
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have : ∀ e : Fin h ↪ U, IsEmpty {i // i ∉ Set.range e} := fun e =>
        Fintype.card_eq_zero_iff.mp ((hfib e).trans hk0)
      rw [hcard, hk0]; simp
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    let G : (Fin h ↪ U) → ℝ := fun e => (∑ i, F (snocEmb e i)) / k
    have hGs : ∀ e, ∑ i, F (snocEmb e i) = k * G e := fun e => by
      simp only [G]; field_simp
    have hGμ : ∑ e, G e = Fintype.card (Fin h ↪ U) * μ := by
      rw [← Finset.sum_div, div_eq_iff hk0'.ne']
      refine (hμ.trans ?_)
      rw [hcard]; ring
    have hGl : ∀ e u w, |G e - G (e.trans (Equiv.swap u w).toEmbedding)| ≤ c := by
      intro e u w
      set e' := e.trans (Equiv.swap u w).toEmbedding with he'
      let σ : {i // i ∉ Set.range e} ≃ {i // i ∉ Set.range e'} :=
        (Equiv.swap u w).subtypeEquiv (by
          intro a
          simp only [Set.mem_range, not_exists, he', Function.Embedding.trans_apply,
            Equiv.coe_toEmbedding]
          exact forall_congr' fun x => not_congr (Equiv.swap u w).injective.eq_iff.symm)
      have e1 : ∑ i, F (snocEmb e' i) = ∑ i, F (snocEmb e' (σ i)) := (σ.sum_comp _).symm
      have e2 : ∀ i, snocEmb e' (σ i) = (snocEmb e i).trans (Equiv.swap u w).toEmbedding := by
        intro i
        ext x
        refine Fin.lastCases ?_ (fun x => ?_) x <;> simp [snocEmb, σ, he']
      simp only [G]
      rw [← sub_div, e1, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hk0', div_le_iff₀ hk0']
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ => c) fun i _ => by rw [e2]; exact hF _ u w).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hfib, mul_comm]
    have hstep : ∀ e : Fin h ↪ U, ∑ i, Real.exp (t * (F (snocEmb e i) - G e)) ≤
        k * Real.exp (t ^ 2 * c ^ 2 / 2) := by
      intro e
      have := mgf_step (fun i => F (snocEmb e i)) c (G e) t hc ?_ (by rw [hfib]; exact hGs e)
      · rwa [hfib] at this
      · intro i i'
        have e2 : snocEmb e i' = (snocEmb e i).trans (Equiv.swap i.1 i'.1).toEmbedding := by
          ext x
          refine Fin.lastCases ?_ (fun x => ?_) x
          · simp [snocEmb]
          · have h1 : e x ≠ i.1 := fun h => i.2 ⟨x, h⟩
            have h2 : e x ≠ i'.1 := fun h => i'.2 ⟨x, h⟩
            simp [snocEmb, Equiv.swap_apply_of_ne_of_ne h1 h2]
        change |F _ - F (snocEmb e i')| ≤ c
        rw [e2]; exact hF _ _ _
    have hih := ih G μ hGl hGμ
    calc ∑ e : Fin h ↪ U, ∑ i, Real.exp (t * (F (snocEquiv h U ⟨e, i⟩) - μ))
        = ∑ e : Fin h ↪ U, Real.exp (t * (G e - μ)) *
            ∑ i, Real.exp (t * (F (snocEmb e i) - G e)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.exp_add]
          congr 1
          change t * (F (snocEmb e i) - μ) = _
          ring
      _ ≤ ∑ e : Fin h ↪ U, Real.exp (t * (G e - μ)) * (k * Real.exp (t ^ 2 * c ^ 2 / 2)) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hstep e) (Real.exp_pos _).le
      _ = (∑ e : Fin h ↪ U, Real.exp (t * (G e - μ))) * (k * Real.exp (t ^ 2 * c ^ 2 / 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (Fintype.card (Fin h ↪ U) * Real.exp (t ^ 2 * c ^ 2 / 2 * h)) *
            (k * Real.exp (t ^ 2 * c ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hih (by positivity)
      _ = _ := by
          rw [hcard]
          have : Real.exp (t ^ 2 * c ^ 2 / 2 * ((h + 1 : ℕ) : ℝ)) =
              Real.exp (t ^ 2 * c ^ 2 / 2 * h) * Real.exp (t ^ 2 * c ^ 2 / 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          rw [this]; ring

open Classical in
/-- Every ordered pair of distinct targets is the image of a given pair equally often. -/
lemma pair_count {U : Type*} [Fintype U] {h : ℕ} (a b : Fin h) (hab : a ≠ b)
    (Gd : Finset (U × U)) (hGd : Gd ⊆ (univ : Finset U).offDiag) :
    ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) ∈ Gd).card *
      (univ : Finset U).offDiag.card = Fintype.card (Fin h ↪ U) * Gd.card := by
  have hconst : ∀ e ∈ (univ : Finset U).offDiag, ∀ e' ∈ (univ : Finset U).offDiag,
      ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) = e).card ≤
      ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) = e').card := by
    rintro ⟨u, w⟩ he ⟨u', w'⟩ he'
    rw [mem_offDiag] at he he'
    obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm U, σ u = u' ∧ σ w = w' := by
      refine ⟨(Equiv.swap u u').trans (Equiv.swap (Equiv.swap u u' w) w'), ?_, ?_⟩
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
        refine Equiv.swap_apply_of_ne_of_ne ?_ he'.2.2
        intro h
        have : Equiv.swap u u' u = Equiv.swap u u' w := by rw [Equiv.swap_apply_left]; exact h
        exact he.2.2 ((Equiv.swap u u').injective this)
      · rw [Equiv.trans_apply, Equiv.swap_apply_left]
    refine Finset.card_le_card_of_injOn (fun φ => φ.trans σ.toEmbedding) ?_ ?_
    · intro φ hφ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.mk.injEq] at hφ ⊢
      simp [hφ.1, hφ.2, h1, h2]
    · intro φ _ ψ _ h
      ext x
      have := DFunLike.congr_fun h x
      exact σ.injective this
  have hsum : ∀ G ⊆ (univ : Finset U).offDiag,
      ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) ∈ G).card =
      ∑ e ∈ G, ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) = e).card := by
    intro G _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun φ : Fin h ↪ U => (φ a, φ b)) (t := G)]
    · refine Finset.sum_congr rfl fun e he => ?_
      congr 1
      ext φ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩
    · intro φ hφ; simpa using hφ
  rcases (univ : Finset U).offDiag.eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · rw [h0] at hGd ⊢
    rw [Finset.subset_empty.mp hGd]; simp
  · set M := ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) = e₀).card
    have hM : ∀ e ∈ (univ : Finset U).offDiag,
        ((univ : Finset (Fin h ↪ U)).filter fun φ => (φ a, φ b) = e).card = M :=
      fun e he => le_antisymm (hconst e he e₀ he₀) (hconst e₀ he₀ e he)
    have h1 := hsum Gd hGd
    rw [Finset.sum_congr rfl fun e he => hM e (hGd he), Finset.sum_const, smul_eq_mul] at h1
    have h2 := hsum _ subset_rfl
    rw [Finset.sum_congr rfl hM, Finset.sum_const, smul_eq_mul, Finset.filter_true_of_mem,
      Finset.card_univ] at h2
    · rw [h1, h2]; ring
    · intro φ _
      simp only [mem_offDiag, mem_univ, true_and]
      exact fun h => hab (φ.injective h)

open Classical in
/-- Changing two values of `φ` changes the count by at most `2 K`. -/
lemma lipschitz {U S' : Type*} [Fintype U] [Fintype S'] {h K : ℕ} (x y : S' → Fin h)
    (hK : ∀ b, (univ.filter fun v => x v = b ∨ y v = b).card ≤ K) (R : U → U → Prop)
    (φ : Fin h ↪ U) (u w : U) :
    (univ.filter fun v => R (φ (x v)) (φ (y v))).card ≤
      (univ.filter fun v => R ((φ.trans (Equiv.swap u w).toEmbedding) (x v))
        ((φ.trans (Equiv.swap u w).toEmbedding) (y v))).card + 2 * K := by
  set T : Finset (Fin h) := univ.filter fun b => φ b = u ∨ φ b = w with hT
  have hTc : T.card ≤ 2 := by
    rw [← Finset.card_map φ]
    refine (Finset.card_le_card (t := {u, w}) ?_).trans Finset.card_le_two
    intro z hz
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
    simpa [hT] using hb
  have h1 : (univ.filter fun v => R (φ (x v)) (φ (y v))) ⊆
      (univ.filter fun v => R ((φ.trans (Equiv.swap u w).toEmbedding) (x v))
        ((φ.trans (Equiv.swap u w).toEmbedding) (y v))) ∪
      T.biUnion fun b => univ.filter fun v => x v = b ∨ y v = b := by
    intro v hv
    rw [mem_filter] at hv
    by_cases hvT : x v ∈ T ∨ y v ∈ T
    · refine mem_union_right _ (mem_biUnion.mpr ?_)
      rcases hvT with h | h
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp⟩
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      simp only [hT, mem_filter, mem_univ, true_and, not_or] at hvT
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      rw [Equiv.swap_apply_of_ne_of_ne hvT.1.1 hvT.1.2,
        Equiv.swap_apply_of_ne_of_ne hvT.2.1 hvT.2.2]
      exact hv.2
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 : (T.biUnion fun b => univ.filter fun v => x v = b ∨ y v = b).card ≤ T.card * K :=
    Finset.card_biUnion_le_card_mul _ _ _ fun b _ => hK b
  have h4 : T.card * K ≤ 2 * K := Nat.mul_le_mul_right _ hTc
  omega

open Classical in
/-- The tail bound for one relation `R`. -/
lemma tail {U S' : Type*} [Fintype U] [Fintype S'] {h K : ℕ} (x y : S' → Fin h)
    (hxy : ∀ v, x v ≠ y v)
    (hK : ∀ b, (univ.filter fun v => x v = b ∨ y v = b).card ≤ K) (R : U → U → Prop)
    (n : ℕ) (hn : h ≤ n) (γ : ℝ) (hγ : 0 < γ) :
    (((univ : Finset (Fin h ↪ U)).filter fun φ =>
      ((univ.filter fun v => R (φ (x v)) (φ (y v))).card : ℝ) <
      (Fintype.card S' : ℝ) * ((((univ : Finset U).offDiag.filter fun e => R e.1 e.2).card : ℝ) /
        ((univ : Finset U).offDiag.card : ℝ)) - γ * n).card : ℝ) ≤
      Fintype.card (Fin h ↪ U) * Real.exp (-(γ ^ 2 / (2 * (2 * (K + 1)) ^ 2) * n)) := by
  set Gd := (univ : Finset U).offDiag.filter fun e => R e.1 e.2 with hGd
  set OD := (univ : Finset U).offDiag with hOD
  set μ : ℝ := (Fintype.card S' : ℝ) * ((Gd.card : ℝ) / (OD.card : ℝ)) with hμ
  set c : ℝ := 2 * (K + 1) with hc
  have hc0 : 0 < c := by positivity
  let F : (Fin h ↪ U) → ℝ := fun φ => ((univ.filter fun v => R (φ (x v)) (φ (y v))).card : ℝ)
  have hFl : ∀ φ u w, |F φ - F (φ.trans (Equiv.swap u w).toEmbedding)| ≤ c := by
    intro φ u w
    have h1 := lipschitz x y hK R φ u w
    have h2 := lipschitz x y hK R (φ.trans (Equiv.swap u w).toEmbedding) u w
    have h3 : (φ.trans (Equiv.swap u w).toEmbedding).trans (Equiv.swap u w).toEmbedding = φ := by
      ext z; simp
    rw [h3] at h2
    have h1' : F φ ≤ F (φ.trans (Equiv.swap u w).toEmbedding) + 2 * K := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this; exact this
    have h2' : F (φ.trans (Equiv.swap u w).toEmbedding) ≤ F φ + 2 * K := by
      have := (Nat.cast_le (α := ℝ)).mpr h2
      push_cast at this; exact this
    rw [abs_le]; constructor <;> linarith
  have hFμ : ∑ φ, F φ = Fintype.card (Fin h ↪ U) * μ := by
    have e1 : ∑ φ, F φ = ∑ v : S', (((univ : Finset (Fin h ↪ U)).filter
        fun φ => (φ (x v), φ (y v)) ∈ Gd).card : ℝ) := by
      simp only [F, Finset.card_filter]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun φ _ => ?_
      have : (φ (x v), φ (y v)) ∈ Gd ↔ R (φ (x v)) (φ (y v)) := by
        simp only [hGd, hOD, mem_filter, mem_offDiag, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun e => hxy v (φ.injective e), h⟩⟩
      simp only [this]
    rw [e1]
    have e2 : ∀ v : S', (((univ : Finset (Fin h ↪ U)).filter
        fun φ => (φ (x v), φ (y v)) ∈ Gd).card : ℝ) =
        Fintype.card (Fin h ↪ U) * ((Gd.card : ℝ) / OD.card) := by
      intro v
      have := pair_count (x v) (y v) (hxy v) Gd (filter_subset _ _)
      rcases Nat.eq_zero_or_pos OD.card with h0 | h0
      · rw [← hOD, h0, mul_zero] at this
        have h1 : (univ : Finset (Fin h ↪ U)).filter (fun φ => (φ (x v), φ (y v)) ∈ Gd) = ∅ := by
          have : Gd = ∅ := by
            rw [← Finset.subset_empty, ← Finset.card_eq_zero.mp h0]; exact filter_subset _ _
          simp [this]
        rw [h1, h0]; simp
      · have h0' : (0 : ℝ) < OD.card := by exact_mod_cast h0
        rw [← mul_div_assoc, eq_div_iff h0'.ne']
        exact_mod_cast this
    rw [Finset.sum_congr rfl fun v _ => e2 v, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  set t : ℝ := γ / c ^ 2 with ht
  have ht0 : 0 < t := by positivity
  have hm := mgf_embedding c (-t) hc0 h F μ hFl hFμ
  set Bad := (univ : Finset (Fin h ↪ U)).filter fun φ => F φ < μ - γ * n with hBad
  have h1 : (Bad.card : ℝ) * Real.exp (t * (γ * n)) ≤ ∑ φ, Real.exp (-t * (F φ - μ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun φ hφ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    refine Real.exp_le_exp.mpr ?_
    have := (mem_filter.mp hφ).2
    nlinarith
  have h2 : Real.exp ((-t) ^ 2 * c ^ 2 / 2 * h) ≤ Real.exp (t * (γ * n) / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hh : (h : ℝ) ≤ n := by exact_mod_cast hn
    have e : (-t) ^ 2 * c ^ 2 = t * γ := by rw [ht]; field_simp
    rw [e]
    have : 0 ≤ t * γ := by positivity
    nlinarith
  have h3 : (Bad.card : ℝ) * Real.exp (t * (γ * n)) ≤
      Fintype.card (Fin h ↪ U) * Real.exp (t * (γ * n) / 2) :=
    h1.trans (hm.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)))
  have h4 : Real.exp (t * (γ * n) / 2) =
      Real.exp (-(γ ^ 2 / (2 * c ^ 2) * n)) * Real.exp (t * (γ * n)) := by
    rw [← Real.exp_add]; congr 1; rw [ht]; field_simp; ring
  rw [h4, ← mul_assoc (Fintype.card (Fin h ↪ U) : ℝ)] at h3
  exact le_of_mul_le_mul_right h3 (Real.exp_pos _)

lemma union_small (γ : ℝ) (hγ : 0 < γ) (K j : ℕ) : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    (2 * (n : ℝ)) ^ j * Real.exp (-(γ ^ 2 / (2 * (2 * (K + 1)) ^ 2) * n)) < 1 := by
  set b : ℝ := γ ^ 2 / (2 * (2 * (K + 1)) ^ 2)
  have hb : 0 < b := by positivity
  have h1 : Filter.Tendsto (fun n : ℕ => 2 ^ j * ((n : ℝ) ^ j * Real.exp (-b * n)))
      Filter.atTop (nhds (2 ^ j * 0)) := by
    refine Filter.Tendsto.const_mul _ ?_
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
    have h2 : Filter.Tendsto (fun x : ℝ => (x / b) ^ j * Real.exp (-x)) Filter.atTop (nhds 0) := by
      have := this.const_mul ((1 / b) ^ j)
      rw [mul_zero] at this
      refine this.congr fun x => ?_
      rw [div_eq_mul_one_div x b, mul_pow]; ring
    have h3 := h2.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hb)
    refine h3.congr fun n => ?_
    simp only [Function.comp]
    rw [mul_div_cancel_left₀ _ hb.ne', neg_mul]
  rw [mul_zero] at h1
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (h1.eventually (gt_mem_nhds one_pos))
  refine ⟨n₀, fun n hn => ?_⟩
  have := hn₀ n hn
  rw [mul_pow, mul_assoc, ← neg_mul]; exact this

open Classical in
lemma lemma4_aux (γ : ℝ) (hγ : 0 < γ) (K j : ℕ) :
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
  obtain ⟨n₀, hn₀⟩ := union_small γ hγ K j
  refine ⟨n₀, fun n hn B U S' O _ _ _ _ hB hBU hO x y hxy hK A => ?_⟩
  let ε := Fintype.equivFin B
  have hK' : ∀ b, (univ.filter fun v => ε (x v) = b ∨ ε (y v) = b).card ≤ K := by
    intro b
    refine le_trans (le_of_eq ?_) (hK (ε.symm b))
    congr 1; ext v; simp [← Equiv.eq_symm_apply]
  obtain ⟨R, hRd⟩ : ∃ R : (Fin j → O) → U → U → Prop,
      ∀ z u w, R z u w ↔ ∃ i, z i ∈ A u ∩ A w := ⟨_, fun _ _ _ => Iff.rfl⟩
  let Bad : (Fin j → O) → Finset (Fin (Fintype.card B) ↪ U) := fun z =>
    univ.filter fun φ =>
      ((univ.filter fun v => R z (φ (ε (x v))) (φ (ε (y v)))).card : ℝ) <
      (Fintype.card S' : ℝ) * ((((univ : Finset U).offDiag.filter fun e => R z e.1 e.2).card : ℝ) /
        ((univ : Finset U).offDiag.card : ℝ)) - γ * n
  have hN : 0 < Fintype.card (Fin (Fintype.card B) ↪ U) := by
    have : Nonempty (Fin (Fintype.card B) ↪ U) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hBU)
    exact Fintype.card_pos
  have hN' : (0 : ℝ) < Fintype.card (Fin (Fintype.card B) ↪ U) := by exact_mod_cast hN
  have hBad : ∀ z, ((Bad z).card : ℝ) ≤ Fintype.card (Fin (Fintype.card B) ↪ U) *
      Real.exp (-(γ ^ 2 / (2 * (2 * (K + 1)) ^ 2) * n)) := fun z =>
    tail (fun v => ε (x v)) (fun v => ε (y v)) (fun v e => hxy v (ε.injective e)) hK' (R z) n hB γ hγ
  have hU : ((univ.biUnion Bad).card : ℝ) < Fintype.card (Fin (Fintype.card B) ↪ U) := by
    have h1 : ((univ.biUnion Bad).card : ℝ) ≤ ∑ z, ((Bad z).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun z _ => hBad z)).trans_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have h2 : ((Fintype.card O ^ j : ℕ) : ℝ) ≤ (2 * (n : ℝ)) ^ j := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hO) _
    have h3 := hn₀ n hn
    set ex := Real.exp (-(γ ^ 2 / (2 * (2 * (K + 1)) ^ 2) * n))
    have h4 : 0 < ex := Real.exp_pos _
    set N : ℝ := (Fintype.card (Fin (Fintype.card B) ↪ U) : ℝ)
    calc _ ≤ (2 * (n : ℝ)) ^ j * (N * ex) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = N * ((2 * (n : ℝ)) ^ j * ex) := by ring
      _ < N * 1 := mul_lt_mul_of_pos_left h3 hN'
      _ = N := mul_one _
  obtain ⟨φ, hφ⟩ : ∃ φ, φ ∉ univ.biUnion Bad := by
    by_contra hcon
    push Not at hcon
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ] at hU
    exact lt_irrefl _ hU
  refine ⟨fun b => φ (ε b), fun a b h => ε.injective (φ.injective h), fun z => ?_⟩
  have h1 : φ ∉ Bad z := fun h => hφ (mem_biUnion.mpr ⟨z, mem_univ _, h⟩)
  simp only [Bad, mem_filter, mem_univ, true_and, not_lt, hRd] at h1
  convert h1

end Erdos1182
