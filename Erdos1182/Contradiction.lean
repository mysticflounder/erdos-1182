import Erdos1182.Failure

/-!
# Lemma 7 and the contradiction of Section 3, for Erdős problem 1182
-/

namespace Erdos1182

open SimpleGraph Finset

/-! ### Real inequalities -/

/-- No clique with 40 vertices. -/
lemma real40 {x d g : ℝ} (hg : g ≤ 1 / 10 ^ 8) (hx : 1 / 20 ≤ x) (hdx : d ≤ x)
    (h : 40 * (2 * x - d) ≤ 1 + x - d + 1640 * g) : False := by
  norm_num at hg
  linarith

/-- Lemma 7, case `ω ≥ 3`. -/
lemma realB {l x d r g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 10 ^ 8) (hx : 1 / 20 ≤ x)
    (hx1 : x ≤ 1 / 2) (hd0 : 0 ≤ d) (hdx : d ≤ l - 1 + x) (hl : l ≤ 1)
    (h3 : 3 * (2 * x - d) ≤ 1 + x - d + 12 * g)
    (hr2 : r * (2 * x - d) ≤ 1 + x - d + 1640 * g)
    (hr3 : l - 2 / 5 ≤ r * (l - 1 + x - d + 8 * g)) :
    d ≤ 1 / 100 ∧ |x - 1 / 5| ≤ 1 / 100 := by
  norm_num at hg
  have hy : 0 < 2 * x - d := by linarith
  have e1 : (l - 2 / 5) * (2 * x - d) ≤ (1 + x - d + 1640 * g) * (l - 1 + x - d + 8 * g) := by
    calc _ ≤ r * (l - 1 + x - d + 8 * g) * (2 * x - d) := mul_le_mul_of_nonneg_right hr3 hy.le
      _ = r * (2 * x - d) * (l - 1 + x - d + 8 * g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hr2 (by linarith)
  have e2 : (1 + x - d + 1640 * g) * (l - 1 + x - d + 8 * g) ≤
      (1 + x - d) * (l - 1 + x - d) + 1 / 50000 := by
    have h1 : g * (l - 1 + x - d) ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    have h2 : g * (1 + x - d) ≤ g * 2 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    have h3 : g * g ≤ g * 1 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    nlinarith
  have e3 : 3 / 5 * (2 * x - d) ≤ (1 + x - d) * (x - d) + 1 / 50000 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : (0 : ℝ) ≤ 1 - x)]
  have e4 : x * (x - 1 / 5) ≤ x * (2 / 5 * d + 3 * g) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hdx' : d ≤ x := by linarith
  have e5 : 2 / 5 * d ≤ 1 / 40000 := by
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hdx')]
  have hd : d ≤ 1 / 10000 := by linarith
  refine ⟨by linarith, abs_le.mpr ⟨?_, by linarith⟩⟩
  by_contra hcon
  push Not at hcon
  nlinarith

/-- Display (11) and the bound for `ξ`. -/
lemma realG {l q d b g : ℝ} (hg0 : 0 < g) (hg : g ≤ 1 / 10 ^ 8) (hl : l ≤ 1) (hl1 : 2 / 3 ≤ l)
    (hq : 1 / 2 ≤ q) (hq1 : q ≤ 701 / 1000) (hd0 : 0 ≤ d)
    (h1 : (l - 2 / 5) * b ≤ l - q - d + 7 * g) (h2 : 2 ≤ 3 * q + d + 5 * g) :
    4443 / 10000 ≤ 1 - b ∧ 2962 / 10000 ≤ (1 - b) * q := by
  norm_num at hg
  have key : ∀ c : ℝ, 2 / 5 ≤ c → c ≤ q + d + 5 * g → b ≤ 5 / 3 * (1 - c) + 1 / 1000000 := by
    intro c hc hc'
    by_contra hcon
    push Not at hcon
    have h3 : (l - 2 / 5) * (5 / 3 * (1 - c) + 1 / 1000000) < (l - 2 / 5) * b :=
      mul_lt_mul_of_pos_left hcon (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hc)]
  have k1 := key q (by linarith) (by linarith)
  have k2 := key (2 - 2 * q) (by linarith) (by linarith)
  rcases le_total q (2 / 3) with h | h
  · refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr h)]
  · refine ⟨by linarith, ?_⟩
    nlinarith

/-- The final comparison `280/729 < 4/9`. -/
lemma realEnd {N p q D X H a e g : ℝ} (hN : 100000000000 ≤ N) (hg : g ≤ 1 / 100000000)
    (hq : p = q * N) (h1 : 2962 / 10000 ≤ D * q) (hD : D ≤ 2) (hX : D * (p - 1) ≤ X)
    (hH : H ≤ (2 / 5 + 2 * g) * N) (hH' : 1 / 5 * N ≤ H) (hXa : X ≤ a)
    (he : e + a * a ≤ a * H) (h2 : 4443 / 10000 * (H * (H - 1)) ≤ 2 * e) : False := by
  have hXlow : (29619 / 100000 : ℝ) * N ≤ X := by
    have : (2962 / 10000 : ℝ) * N ≤ D * q * N := mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hq] at hX
    linarith
  have hH2 : g * N ≤ 1 / 100000000 * N := mul_le_mul_of_nonneg_right hg (by linarith)
  have haH : 74 / 100 * H ≤ a := by linarith
  have h3 : 2 * (a * (H - a)) ≤ 2 * (74 / 100) * (26 / 100) * (H * H) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr haH) (by linarith : (0 : ℝ) ≤ a - 26 / 100 * H)]
  have h4 : 1000 * H ≤ H * H := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  linarith

section Main

variable {n ℓ h j : ℕ} {γ : ℝ} {J : SimpleGraph (Fin (2 * n - 1))}
  {P : Finset (Fin (2 * n - 1))}
variable (hJ : J.CliqueFree 3) (hPc : P.card = J.indepNum)

set_option maxHeartbeats 1000000 in
-- one long proof with many real inequalities
include hJ hPc in
/-- Lemma 7 (dichotomy), with explicit error terms. -/
lemma dich (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 10 ^ 8) (hn : 1000 ≤ γ * n) (hℓn : (ℓ : ℝ) ≤ n)
    (hℓ : (2 / 3 : ℝ) * n ≤ ℓ) (hp : (1 / 2 : ℝ) * n ≤ P.card)
    (h6 : (1 / 20 : ℝ) * n ≤ ℓ - P.card) {U D : Finset (Fin (2 * n - 1))} (hDP : Disjoint D P)
    (hU : (1 / 5 : ℝ) * n ≤ U.card) (hD : D.card + P.card + 1 ≤ ℓ)
    (hF1 : ((ℓ : ℝ) - 2 / 5 * n) * (1 - dens (FE J P U D (γ * n))) ≤
        ℓ - P.card - D.card + 7 * γ * n) :
    (2 * n : ℝ) ≤ 3 * P.card + D.card + 5 * γ * n ∧
    (((FE J P U D (γ * n)).CliqueFree 3 ∧ (P.card + D.card : ℝ) ≤ (7 / 10 + 8 * γ) * n) ∨
     (¬ (FE J P U D (γ * n)).CliqueFree 3 ∧ (D.card : ℝ) ≤ 1 / 100 * n ∧
        (79 / 100 : ℝ) * n ≤ P.card ∧ (P.card : ℝ) ≤ 81 / 100 * n)) := by
  classical
  set E := FE J P U D (γ * n) with hE
  have hnpos : (0 : ℝ) < n := by
    by_contra hcon
    nlinarith [mul_nonneg hγ.le (not_lt.mp hcon |> neg_nonneg.mpr)]
  have hn1 : 1 ≤ n := by exact_mod_cast (Nat.cast_pos.mp hnpos)
  have hD' : (D.card : ℝ) + P.card + 1 ≤ ℓ := by exact_mod_cast hD
  have hF3 : ∀ r : ℕ, ¬ E.CliqueFree r → (r : ℝ) * (2 * n - 1 - 2 * P.card - D.card) ≤
      2 * n - 1 - P.card - D.card + (r : ℝ) ^ 2 * (γ * n) := by
    intro r hr
    simp only [CliqueFree, not_forall, not_not] at hr
    obtain ⟨s, hs⟩ := hr
    have := F3 hJ hPc hn1 hγ hDP s hs.1
    rwa [hs.2] at this
  obtain ⟨l, hl⟩ : ∃ l : ℝ, (ℓ : ℝ) = l * n := ⟨ℓ / n, by field_simp⟩
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (P.card : ℝ) = (1 - x) * n := ⟨1 - P.card / n, by field_simp; ring⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, (D.card : ℝ) = d * n := ⟨D.card / n, by field_simp⟩
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ d * n := hd ▸ Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_left this hnpos
  have cancel : ∀ a b : ℝ, a * n ≤ b * n → a ≤ b := fun a b hab => le_of_mul_le_mul_right hab hnpos
  have hF3' : ∀ r : ℕ, ¬ E.CliqueFree r → (r : ℝ) * (2 * x - d) ≤
      1 + x - d + ((r : ℝ) ^ 2 + r) * γ := by
    intro r hr
    have h1 := hF3 r hr
    rw [hx, hd] at h1
    refine cancel _ _ ?_
    have : (r : ℝ) * 1 ≤ r * (γ * n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  rw [hl, hx] at h6 hD'
  rw [hl] at hℓn hℓ
  rw [hx] at hp
  rw [hd] at hD'
  have hl1 : l ≤ 1 := cancel _ _ (by linarith)
  have hl2 : 2 / 3 ≤ l := cancel _ _ (by linarith)
  have hx1 : x ≤ 1 / 2 := by have := cancel (1 / 2) (1 - x) hp; linarith
  have h6' : 1 / 20 ≤ l - (1 - x) := cancel _ _ (by linarith)
  have hdx : d ≤ l - 1 + x := cancel _ _ (by linarith)
  have hx0 : 1 / 20 ≤ x := by linarith
  have hγ' : γ ≤ 1 / 100000000 := by norm_num at hγ1 ⊢; exact hγ1
  have h40 : E.CliqueFree 40 := by
    by_contra hcon
    have := hF3' 40 hcon
    push_cast at this
    exact real40 hγ1 hx0 (by linarith) (by linarith)
  have hexr : ∃ r, E.CliqueFree (r + 1) := ⟨39, h40⟩
  obtain ⟨r, hrf, hr39, hrn⟩ : ∃ r, E.CliqueFree (r + 1) ∧ r ≤ 39 ∧ ¬ E.CliqueFree r := by
    refine ⟨Nat.find hexr, Nat.find_spec hexr, Nat.find_min' hexr h40, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hexr) with h0 | h0
    · rw [h0]; intro hc; exact hc ∅ (by simp [isNClique_iff])
    · have := Nat.find_min hexr (m := Nat.find hexr - 1) (by omega)
      rwa [Nat.sub_add_cancel h0] at this
  have hm1 : (200 : ℝ) ≤ γ * U.card := by nlinarith
  have hm2 : (200 : ℝ) ≤ U.card := by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
  have hr1 : 1 ≤ r := by
    by_contra h0
    have h0 : r = 0 := by omega
    rw [h0, zero_add, cliqueFree_one, Finset.isEmpty_coe_sort] at hrf
    rw [hrf] at hm2; simp at hm2; linarith
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr39' : (r : ℝ) ≤ 39 := by exact_mod_cast hr39
  -- Turán
  have hT : 1 - γ ≤ r * (1 - dens E) := by
    have h1 := (Nat.mul_le_mul_left (2 * r) hrf.card_edgeFinset_le).trans mul_turanNumber_le
    rw [← ncard_edge, Fintype.card_coe] at h1
    have h1' : 2 * (r : ℝ) * E.edgeSet.ncard ≤ (r - 1) * (U.card : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast [Nat.cast_sub hr1] at this
      exact this
    rw [dens, Fintype.card_coe]
    set m : ℝ := (U.card : ℝ)
    have hmm : 0 < m * (m - 1) := by nlinarith
    rw [one_sub_div hmm.ne', ← mul_div_assoc, le_div_iff₀ hmm]
    have h2 : m * (r - 1 : ℝ) ≤ m * (γ * (m - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have hF1' : (l - 2 / 5) * (1 - dens E) ≤ l - 1 + x - d + 7 * γ := by
    refine cancel _ _ ?_
    rw [hl, hx, hd] at hF1
    linarith
  have hr3 : l - 2 / 5 ≤ r * (l - 1 + x - d + 8 * γ) := by
    have h1 : (l - 2 / 5) * (1 - γ) ≤ (l - 2 / 5) * (r * (1 - dens E)) :=
      mul_le_mul_of_nonneg_left hT (by linarith)
    have h2 : (r : ℝ) * ((l - 2 / 5) * (1 - dens E)) ≤ r * (l - 1 + x - d + 7 * γ) :=
      mul_le_mul_of_nonneg_left hF1' (by linarith)
    have h3 : (l - 2 / 5) * γ ≤ 1 * γ := mul_le_mul_of_nonneg_right (by linarith) hγ.le
    have h4 : 1 * γ ≤ r * γ := mul_le_mul_of_nonneg_right hr1' hγ.le
    nlinarith
  have hr2 : 2 ≤ r := by
    by_contra h0
    have h0 : r = 1 := by omega
    rw [h0] at hr3; push_cast at hr3; linarith
  have hmono : ∀ a, a ≤ r → ¬ E.CliqueFree a := fun a ha hc => hrn (hc.mono ha)
  refine ⟨?_, ?_⟩
  · have := hF3' 2 (hmono 2 hr2)
    push_cast at this
    rw [hx, hd]
    have h2 : 2 ≤ 3 * (1 - x) + d + 6 * γ := by linarith
    have h5 := hF3 2 (hmono 2 hr2)
    push_cast at h5
    rw [hx, hd] at h5
    linarith
  · rcases Nat.lt_or_ge r 3 with h3 | h3
    · left
      have h0 : r = 2 := by omega
      refine ⟨by rw [h0] at hrf; exact hrf, ?_⟩
      rw [h0] at hr3; push_cast at hr3
      rw [hx, hd]
      have h7 : 1 - x + d ≤ 7 / 10 + 8 * γ := by linarith
      have h8 := mul_le_mul_of_nonneg_right h7 hnpos.le
      rwa [add_mul] at h8
    · right
      have k1 := hF3' 3 (hmono 3 h3)
      push_cast at k1
      have k2 := hF3' r hrn
      have k3 : ((r : ℝ) ^ 2 + r) * γ ≤ 1640 * γ :=
        mul_le_mul_of_nonneg_right (by nlinarith) hγ.le
      obtain ⟨c1, c2⟩ := realB hγ hγ1 hx0 hx1 hd0 hdx hl1 (by linarith)
        (by linarith) hr3
      rw [abs_le] at c2
      refine ⟨hmono 3 h3, ?_, ?_, ?_⟩
      · rw [hd]; exact mul_le_mul_of_nonneg_right c1 hnpos.le
      · rw [hx]; exact mul_le_mul_of_nonneg_right (by linarith) hnpos.le
      · rw [hx]; exact mul_le_mul_of_nonneg_right (by linarith) hnpos.le

lemma exists_large_degree {α : Type*} [Fintype α] [DecidableEq α] (E : SimpleGraph α)
    [DecidableRel E.Adj] (h : 2 ≤ Fintype.card α) :
    ∃ v, dens E * (Fintype.card α - 1) ≤ E.degree v := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, -, hv⟩ := Finset.exists_le_of_sum_le (s := (univ : Finset α))
    (f := fun _ => dens E * (Fintype.card α - 1)) (g := fun v => (E.degree v : ℝ))
    Finset.univ_nonempty (by
      have h1 : ∑ v, (E.degree v : ℝ) = 2 * E.edgeSet.ncard := by
        rw [ncard_edge]; exact_mod_cast E.sum_degrees_eq_twice_card_edges
      rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, dens]
      have h2 : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast h
      have h3 : (Fintype.card α : ℝ) ≠ 0 := by positivity
      have h4 : (Fintype.card α : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      exact le_rfl)
  exact ⟨v, hv⟩

/-- A triangle-free graph with independence number `a` has at most `a (m - a)` edges. -/
lemma triangleFree_edges {α : Type*} [Fintype α] [DecidableEq α] (E : SimpleGraph α)
    (hE : E.CliqueFree 3) :
    E.edgeSet.ncard + E.indepNum * E.indepNum ≤ E.indepNum * Fintype.card α := by
  classical
  obtain ⟨I, hI⟩ := E.exists_isNIndepSet_indepNum
  have h1 : E.edgeFinset ⊆ Iᶜ.biUnion fun v => E.incidenceFinset v := by
    intro e he
    induction e with | _ a b
    rw [mem_edgeFinset, mem_edgeSet] at he
    by_cases ha : a ∈ I
    · have hb : b ∉ I := fun hb => hI.1 ha hb he.ne he
      exact mem_biUnion.mpr ⟨b, by simpa using hb, by
        rw [mem_incidenceFinset]; exact ⟨he, by simp⟩⟩
    · exact mem_biUnion.mpr ⟨a, by simpa using ha, by
        rw [mem_incidenceFinset]; exact ⟨he, by simp⟩⟩
  have h2 : (Iᶜ.biUnion fun v => E.incidenceFinset v).card ≤ Iᶜ.card * E.indepNum := by
    refine Finset.card_biUnion_le_card_mul _ _ _ fun v _ => ?_
    rw [E.card_incidenceFinset_eq_degree, ← E.card_neighborFinset_eq_degree]
    refine IsIndepSet.card_le_indepNum ?_
    rw [coe_neighborFinset]; exact isIndepSet_neighborSet_of_triangleFree E hE v
  have h3 := (Finset.card_le_card h1).trans h2
  have h4 := Finset.card_compl_add_card I
  rw [hI.2] at h4
  rw [ncard_edge, ← h4]
  nlinarith

set_option maxHeartbeats 1000000 in
-- one long proof with many real inequalities
include hJ hPc in
/-- Section 3 of the informal proof. -/
theorem no_fail (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 10 ^ 8) (hj0 : 0 < j) (hj : (1 - γ / 2) ^ j ≤ γ)
    (hn : 1000 ≤ γ * n) (hℓn : ℓ ≤ n) (h3 : 2 * n ≤ 2 * P.card + ℓ) (hpℓ : P.card < ℓ)
    (hh : (1 / 5 : ℝ) * n ≤ h) (hh' : (h : ℝ) ≤ (2 / 5 + 2 * γ) * n)
    (hF : Fail J P n ℓ h j γ) : False := by
  classical
  have hγ' : γ ≤ 1 / 100000000 := by norm_num at hγ1 ⊢; exact hγ1
  have hnpos : (0 : ℝ) < n := by
    by_contra hcon
    nlinarith [mul_nonneg hγ.le (not_lt.mp hcon |> neg_nonneg.mpr)]
  have hn1 : 1 ≤ n := by exact_mod_cast (Nat.cast_pos.mp hnpos)
  have hnbig : (100000000000 : ℝ) ≤ n := by nlinarith
  have hℓn' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓn
  have h3' : (2 * n : ℝ) ≤ 2 * P.card + ℓ := by exact_mod_cast h3
  have hpℓ' : (P.card : ℝ) < ℓ := by exact_mod_cast hpℓ
  have hℓ : (2 / 3 : ℝ) * n ≤ ℓ := by linarith
  have hp : (1 / 2 : ℝ) * n ≤ P.card := by linarith
  have hγn : γ * n ≤ 1 / 100000000 * n := mul_le_mul_of_nonneg_right hγ' hnpos.le
  have hhp : h ≤ P.card := by
    have : (h : ℝ) ≤ P.card := by nlinarith
    exact_mod_cast this
  have hh2 : 2 ≤ h := by
    have : (2 : ℝ) ≤ h := by linarith
    exact_mod_cast this
  have h6 := lemma6 hJ hPc hγ (by linarith) hj0 (by linarith) hℓn hℓ hF hhp hp
  have L5 := fun U hUP hU => lemma5 (J := J) (P := P) hγ (by linarith) hj hh2 hn1 hℓn
    (by linarith) hF U hUP hU
  obtain ⟨D₁, hD₁P, hD₁, hF₁⟩ := L5 P subset_rfl hhp
  obtain ⟨g₁, dich₁⟩ := dich hJ hPc hγ hγ1 hn hℓn' hℓ hp h6 hD₁P (by linarith) hD₁ hF₁
  set E₁ := FE J P P D₁ (γ * n) with hE₁
  have hP2 : 2 ≤ Fintype.card P := by rw [Fintype.card_coe]; omega
  obtain ⟨v, hv⟩ := exists_large_degree E₁ hP2
  rw [Fintype.card_coe] at hv
  set X : Finset (Fin (2 * n - 1)) := (E₁.neighborFinset v).map (Function.Embedding.subtype _)
    with hX
  have hXc : (X.card : ℝ) = E₁.degree v := by
    rw [hX, Finset.card_map, E₁.card_neighborFinset_eq_degree]
  have hXP : X ⊆ P := by
    intro u hu
    obtain ⟨u', _, rfl⟩ := mem_map.mp hu
    exact u'.2
  have hXv : ∀ u ∈ X, (((bl J P u ∩ bl J P v) \ D₁).card : ℝ) < γ * n := by
    intro u hu
    obtain ⟨u', hu', rfl⟩ := mem_map.mp hu
    exact ((mem_neighborFinset _ _ _).mp hu').symm.2
  set T : Finset (Fin (2 * n - 1)) := (Pᶜ \ bl J P v) ∪ D₁ with hT
  have hTc : (T.card : ℝ) ≤ P.card + D₁.card := by
    have e1 : (Pᶜ \ bl J P v) ⊆ J.neighborFinset v := by
      intro z
      simp only [bl, mem_sdiff, mem_compl, mem_filter, mem_univ, true_and, mem_neighborFinset,
        J.adj_comm v z]
      tauto
    have e2 := (Finset.card_le_card e1).trans (deg_le hJ hPc (v : Fin (2 * n - 1)))
    have e3 := Finset.card_union_le (Pᶜ \ bl J P v) D₁
    exact_mod_cast e3.trans (Nat.add_le_add_right e2 _)
  have hXT : ∀ u ∈ X, (2 * n - 1 - 2 * P.card - γ * n : ℝ) ≤ (bl J P u ∩ T).card := by
    intro u hu
    have e1 : bl J P u ⊆ (bl J P u ∩ T) ∪ ((bl J P u ∩ bl J P v) \ D₁) := by
      intro z hz
      have hzP : z ∉ P := by
        simp only [bl, mem_filter, mem_univ, true_and] at hz
        exact hz.1
      simp only [hT, mem_union, mem_inter, mem_sdiff, mem_compl]
      tauto
    have e2 := (Finset.card_le_card e1).trans (Finset.card_union_le _ _)
    have e3 := bl_card hJ hPc u
    have e4 := hXv u hu
    have e5 : (2 * n : ℝ) ≤ (bl J P u ∩ T).card + ((bl J P u ∩ bl J P v) \ D₁).card
        + 2 * P.card + 1 := by exact_mod_cast (by omega)
    linarith
  have hd₁ : (0 : ℝ) ≤ D₁.card := Nat.cast_nonneg _
  rcases dich₁ with ⟨-, ha⟩ | ⟨-, hb1, hb2, hb3⟩
  · -- case (a)
    obtain ⟨U, hUP, hUc, hUX⟩ : ∃ U ⊆ P, U.card = h ∧ (U ⊆ X ∨ X ⊆ U) := by
      rcases le_total h X.card with hle | hle
      · obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hle
        exact ⟨U, hU.trans hXP, hUc, Or.inl hU⟩
      · obtain ⟨U, hU1, hU2, hUc⟩ := Finset.exists_subsuperset_card_eq hXP hle hhp
        exact ⟨U, hU2, hUc, Or.inr hU1⟩
    obtain ⟨D₂, hD₂P, hD₂, hF₂⟩ := L5 U hUP hUc.ge
    obtain ⟨g₂, dich₂⟩ := dich hJ hPc hγ hγ1 hn hℓn' hℓ hp h6 hD₂P (by rw [hUc]; exact hh) hD₂ hF₂
    have hd₂ : (0 : ℝ) ≤ D₂.card := Nat.cast_nonneg _
    rcases dich₂ with ⟨hE₂3, ha₂⟩ | ⟨-, -, hb2, -⟩
    swap
    · linarith
    set E₂ := FE J P U D₂ (γ * n) with hE₂
    have hind : ∀ u w : U, (u : Fin (2 * n - 1)) ∈ X → (w : Fin (2 * n - 1)) ∈ X →
        ¬ E₂.Adj u w := by
      intro u w hu hw huw
      have e1 := hXT u hu
      have e2 := hXT w hw
      have e3 := Finset.card_union_add_card_inter (bl J P u ∩ T) (bl J P w ∩ T)
      have e4 : (bl J P u ∩ T ∪ bl J P w ∩ T).card ≤ T.card :=
        Finset.card_le_card (union_subset inter_subset_right inter_subset_right)
      have e5 : (bl J P u ∩ T ∩ (bl J P w ∩ T)).card ≤
          ((bl J P u ∩ bl J P w) \ D₂).card + D₂.card := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro z; simp only [mem_inter, mem_union, mem_sdiff]; tauto
      have e6 := huw.2
      have e3' : ((bl J P u ∩ T ∪ bl J P w ∩ T).card : ℝ) + (bl J P u ∩ T ∩ (bl J P w ∩ T)).card
        = (bl J P u ∩ T).card + (bl J P w ∩ T).card := by exact_mod_cast e3
      have e4' : ((bl J P u ∩ T ∪ bl J P w ∩ T).card : ℝ) ≤ T.card := by exact_mod_cast e4
      have e5' : ((bl J P u ∩ T ∩ (bl J P w ∩ T)).card : ℝ) ≤
          ((bl J P u ∩ bl J P w) \ D₂).card + D₂.card := by exact_mod_cast e5
      linarith
    rcases hUX with hUX | hXU
    · -- no edges
      have : E₂.edgeSet = ∅ := by
        rw [SimpleGraph.edgeSet_eq_empty]
        ext u w
        simp only [bot_adj, iff_false]
        exact hind u w (hUX u.2) (hUX w.2)
      rw [dens, this, Set.ncard_empty] at hF₂
      simp only [Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one] at hF₂
      linarith
    · have hXa : X.card ≤ E₂.indepNum := by
        have e1 : E₂.IsIndepSet ((univ.filter fun u : U => (u : Fin (2 * n - 1)) ∈ X : Finset U) :
            Set U) := by
          intro u hu w hw _
          rw [mem_coe, mem_filter] at hu hw
          exact hind u w hu.2 hw.2
        have e2 := IsIndepSet.card_le_indepNum e1
        rw [← Finset.card_map (Function.Embedding.subtype _)] at e2
        convert e2 using 2
        ext u
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply]
        exact ⟨fun hu => ⟨⟨u, hXU hu⟩, hu, rfl⟩, fun ⟨u', hu', e⟩ => e ▸ hu'⟩
      have hed := triangleFree_edges E₂ hE₂3
      rw [Fintype.card_coe, hUc] at hed
      have hed' : (E₂.edgeSet.ncard : ℝ) + (E₂.indepNum : ℝ) * E₂.indepNum ≤ E₂.indepNum * h := by
        exact_mod_cast hed
      have hXa' : (X.card : ℝ) ≤ E₂.indepNum := by exact_mod_cast hXa
      -- normalise
      obtain ⟨l, hl⟩ : ∃ l : ℝ, (ℓ : ℝ) = l * n := ⟨ℓ / n, by field_simp⟩
      obtain ⟨q, hq⟩ : ∃ q : ℝ, (P.card : ℝ) = q * n := ⟨P.card / n, by field_simp⟩
      have cancel : ∀ a b : ℝ, a * n ≤ b * n → a ≤ b :=
        fun a b hab => le_of_mul_le_mul_right hab hnpos
      have G : ∀ (D : Finset (Fin (2 * n - 1))) (b : ℝ),
          ((ℓ : ℝ) - 2 / 5 * n) * b ≤ ℓ - P.card - D.card + 7 * γ * n →
          (2 * n : ℝ) ≤ 3 * P.card + D.card + 5 * γ * n →
          4443 / 10000 ≤ 1 - b ∧ 2962 / 10000 ≤ (1 - b) * q := by
        intro D b k1 k2
        obtain ⟨d, hd⟩ : ∃ d : ℝ, (D.card : ℝ) = d * n := ⟨D.card / n, by field_simp⟩
        have hd0 : 0 ≤ d := by
          have : (0 : ℝ) ≤ d * n := hd ▸ Nat.cast_nonneg _
          exact nonneg_of_mul_nonneg_left this hnpos
        rw [hl, hq, hd] at k1
        rw [hq, hd] at k2
        rw [hl] at hℓn' hℓ
        rw [hq] at hp ha
        refine realG (l := l) (q := q) (d := d) hγ hγ1 (cancel _ _ (by linarith)) (cancel _ _ (by linarith))
          (cancel _ _ hp) (cancel _ _ (by linarith)) hd0 (cancel _ _ (by linarith))
          (cancel _ _ (by linarith))
      obtain ⟨-, G1⟩ := G D₁ _ hF₁ g₁
      obtain ⟨G2, -⟩ := G D₂ _ hF₂ g₂
      rw [sub_sub_cancel] at G1 G2
      have hdens1 : dens E₁ ≤ 2 := by
        by_contra hcon
        have e1 : (E₁.degree v : ℝ) ≤ P.card := by
          rw [← hXc]; exact_mod_cast Finset.card_le_card hXP
        nlinarith
      have hH : (0 : ℝ) < (h : ℝ) * (h - 1) := mul_pos (by linarith) (by linarith)
      rw [dens, Fintype.card_coe, hUc, le_div_iff₀ hH] at G2
      rw [hXc] at hXa'
      exact realEnd hnbig hγ' hq G1 hdens1 hv hh' hh hXa' hed' G2
  · -- case (b)
    have hXh : h ≤ X.card := by
      have hb : 64 / 100 ≤ dens E₁ := by
        by_contra hcon
        push Not at hcon
        have : ((ℓ : ℝ) - 2 / 5 * n) * (36 / 100) ≤ (ℓ - 2 / 5 * n) * (1 - dens E₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      have : (h : ℝ) ≤ X.card := by
        rw [hXc]
        refine le_trans ?_ hv
        have : (64 / 100 : ℝ) * (P.card - 1) ≤ dens E₁ * (P.card - 1) :=
          mul_le_mul_of_nonneg_right hb (by linarith)
        linarith
      exact_mod_cast this
    obtain ⟨D₂, hD₂P, hD₂, hF₂⟩ := L5 X hXP hXh
    have hXh' : (h : ℝ) ≤ X.card := by exact_mod_cast hXh
    obtain ⟨-, dich₂⟩ := dich hJ hPc hγ hγ1 hn hℓn' hℓ hp h6 hD₂P (hh.trans hXh') hD₂ hF₂
    have hd₂ : (0 : ℝ) ≤ D₂.card := Nat.cast_nonneg _
    rcases dich₂ with ⟨-, ha₂⟩ | ⟨hcl, hc1, -, -⟩
    · linarith
    simp only [CliqueFree, not_forall, not_not] at hcl
    obtain ⟨s, hs⟩ := hcl
    have k := sets_bound (fun u : X => (bl J P u ∩ T) \ D₂) T
      (2 * n - 1 - 2 * P.card - γ * n - D₂.card) (γ * n) (by positivity) s ?_ ?_ ?_
    · rw [hs.2] at k
      push_cast at k
      linarith
    · intro u _; exact sdiff_subset.trans inter_subset_right
    · intro u _
      have e1 := hXT u u.2
      have e2 := Finset.le_card_sdiff D₂ (bl J P u ∩ T)
      have e3 : ((bl J P (u : Fin (2 * n - 1)) ∩ T).card : ℝ) ≤
          ((bl J P (u : Fin (2 * n - 1)) ∩ T) \ D₂).card + D₂.card := by
        exact_mod_cast (by omega)
      linarith
    · intro u hu w hw hne
      have := (hs.1 hu hw hne).2
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) this.le
      intro z; simp only [mem_inter, mem_sdiff]; tauto

end Main

end Erdos1182
