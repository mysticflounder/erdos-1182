import Erdos1182.Contradiction
import Erdos1182.Placement

/-!
# Every sparse core embeds: the derivation of `Fail` and the end of the proof, for problem 1182
-/

namespace Erdos1182

open SimpleGraph Finset

open Classical in
/-- The vertices of degree two all of whose neighbours have degree at most `K`. -/
noncomputable def goodS {V : Type*} [Fintype V] (H : SimpleGraph V) (K : ℕ) : Finset V :=
  (degTwo H).filter fun v => ∀ b, H.Adj v b → (H.neighborSet b).ncard ≤ K

lemma mem_goodS {V : Type*} [Fintype V] {H : SimpleGraph V} {K : ℕ} {v : V} :
    v ∈ goodS H K ↔ v ∈ degTwo H ∧ ∀ b, H.Adj v b → (H.neighborSet b).ncard ≤ K := by
  classical simp [goodS]

lemma goodS_subset {V : Type*} [Fintype V] (H : SimpleGraph V) (K : ℕ) :
    goodS H K ⊆ degTwo H := fun _ hv => (mem_goodS.mp hv).1

/-- Display (4) in integers: with `h₁` hubs, `|S'| ≥ ℓ - 2k - 3h₁` and `(K - 1) h₁ ≤ 2k`. -/
lemma goodS_count {V : Type*} [Fintype V] (H : SimpleGraph V) (K : ℕ) (hK : 2 ≤ K)
    (hd : ∀ v, 2 ≤ (H.neighborSet v).ncard) :
    ∃ h₁ : ℕ, 3 * Fintype.card V ≤ (goodS H K).card + 2 * H.edgeSet.ncard + 3 * h₁ ∧
      h₁ * (K - 1) + 2 * Fintype.card V ≤ 2 * H.edgeSet.ncard := by
  classical
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [← ncard_edge] at hsum
  simp only [ncard_nbr] at hd
  set Hb : Finset V := univ.filter fun b => K < H.degree b with hHb
  refine ⟨Hb.card, ?_, ?_⟩
  · have h1 : ∑ v : V, ((if v ∉ degTwo H then 1 else 0) + (if v ∈ Hb then H.degree v else 0) + 2) ≤
        ∑ v : V, (H.degree v + 3 * if v ∈ Hb then 1 else 0) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have h2 := hd v
      have h3 : v ∈ degTwo H ↔ H.degree v = 2 := by rw [mem_degTwo, ncard_nbr]
      have h4 : v ∈ Hb ↔ K < H.degree v := by simp [hHb]
      by_cases h5 : v ∈ Hb <;> by_cases h6 : v ∈ degTwo H <;> simp only [h5, h6, not_true_eq_false,
        not_false_eq_true, ↓reduceIte]
      · have := h4.mp h5; have := h3.mp h6; omega
      · omega
      · have := h3.mp h6; omega
      · have : ¬ H.degree v = 2 := fun h => h6 (h3.mpr h)
        omega
    have e1 : ∑ v : V, (if v ∉ degTwo H then 1 else 0) = (degTwo H)ᶜ.card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp
    have e2 : ∑ v : V, (if v ∈ Hb then H.degree v else 0) = ∑ v ∈ Hb, H.degree v := by
      rw [← Finset.sum_filter]; congr 1; ext v; simp
    have e3 : ∑ v : V, (if v ∈ Hb then 1 else 0) = Hb.card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      e1, e2, e3, hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ] at h1
    have h7 : (degTwo H \ goodS H K).card ≤ ∑ v ∈ Hb, H.degree v := by
      refine le_trans (Finset.card_le_card (t := Hb.biUnion fun b => H.neighborFinset b) ?_)
        (Finset.card_biUnion_le.trans (le_of_eq ?_))
      · intro v hv
        simp only [mem_goodS, mem_sdiff, not_and, not_forall, not_le] at hv
        obtain ⟨hvS, hv⟩ := hv
        obtain ⟨b, hb, hbK⟩ := hv hvS
        rw [ncard_nbr] at hbK
        exact mem_biUnion.mpr ⟨b, by simpa [hHb] using hbK, by simpa using hb.symm⟩
      · exact Finset.sum_congr rfl fun b _ => H.card_neighborFinset_eq_degree b
    have h8 := Finset.card_sdiff_add_card_eq_card (goodS_subset H K)
    have h9 := Finset.card_compl_add_card (degTwo H)
    omega
  · have h1 : ∑ v : V, ((if v ∈ Hb then 1 else 0) * (K - 1) + 2) ≤ ∑ v : V, H.degree v := by
      refine Finset.sum_le_sum fun v _ => ?_
      have h2 := hd v
      have h4 : v ∈ Hb ↔ K < H.degree v := by simp [hHb]
      by_cases h5 : v ∈ Hb <;> simp only [h5, ↓reduceIte]
      · have := h4.mp h5; omega
      · omega
    have e3 : ∑ v : V, (if v ∈ Hb then 1 else 0) = Hb.card := by
      rw [← Finset.card_filter]; congr 1; ext v; simp
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, e3, hsum, Finset.sum_const, smul_eq_mul,
      Finset.card_univ] at h1
    omega

/-- Lemma 4 and display (6) give the hypothesis `Fail`. -/
lemma fail_of_core (γ : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1 / 100) (j : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ℓ : ℕ) (H : SimpleGraph (Fin ℓ)), ℓ ≤ n →
      (∀ v, 2 ≤ (H.neighborSet v).ncard) →
      H.IsIndepSet {v | (H.neighborSet v).ncard = 2} →
      (H.edgeSet.ncard : ℝ) ≤ ℓ + (1 / 5 + γ) * n →
      ∀ J : SimpleGraph (Fin (2 * n - 1)), ¬ H.IsContained Jᶜ →
      ∀ P : Finset (Fin (2 * n - 1)), J.IsIndepSet (P : Set (Fin (2 * n - 1))) →
      0 < (degTwo H)ᶜ.card → Fail J P n ℓ (degTwo H)ᶜ.card j γ := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / γ + 2)
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ K := by have : 0 < 1 / γ := by positivity
                             linarith
    exact_mod_cast this
  obtain ⟨n₀, hn₀⟩ := lemma4_aux γ hγ K j
  refine ⟨n₀, fun n hn ℓ H hℓn hd hS he J hHJ P hP hB U hUP hU => ?_⟩
  -- the size of `S'`
  have hs' : (ℓ : ℝ) - (2 / 5 + 5 * γ) * n ≤ (goodS H K).card := by
    obtain ⟨h₁, c1, c2⟩ := goodS_count H K hK2 hd
    rw [Fintype.card_fin] at c1 c2
    have c1' : 3 * (ℓ : ℝ) ≤ (goodS H K).card + 2 * H.edgeSet.ncard + 3 * h₁ := by
      exact_mod_cast c1
    have c2' : (h₁ : ℝ) * (K - 1) + 2 * ℓ ≤ 2 * H.edgeSet.ncard := by
      have := (Nat.cast_le (α := ℝ)).mpr c2
      push_cast [Nat.cast_sub (show 1 ≤ K by omega)] at this
      exact this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have c3 : (h₁ : ℝ) * (1 / γ) ≤ 2 * (1 / 5 + γ) * n := by
      have : (h₁ : ℝ) * (1 / γ) ≤ h₁ * (K - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have c4 : (h₁ : ℝ) ≤ γ * n := by
      have h5 : (h₁ : ℝ) = γ * (h₁ * (1 / γ)) := by field_simp
      have h6 : 2 * (1 / 5 + γ) * (n : ℝ) ≤ 1 * n :=
        mul_le_mul_of_nonneg_right (by linarith) hn0
      rw [h5]
      exact mul_le_mul_of_nonneg_left (by linarith) hγ.le
    linarith
  -- the two neighbours of a vertex of degree two
  have hnb : ∀ v : {v // v ∈ goodS H K}, ∃ a b : {b // b ∉ degTwo H}, a ≠ b ∧
      ∀ w, H.Adj v w ↔ w = a ∨ w = b := by
    rintro ⟨v, hv⟩
    have hvS : v ∈ degTwo H := (mem_goodS.mp hv).1
    have hv2 := mem_degTwo.mp hvS
    obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp hv2
    have hw : ∀ w, H.Adj v w ↔ w = a ∨ w = b := fun w => by
      rw [← mem_neighborSet, hN]; simp
    have hout : ∀ w, H.Adj v w → w ∉ degTwo H := fun w hvw hwS =>
      hS hv2 (mem_degTwo.mp hwS) hvw.ne hvw
    exact ⟨⟨a, hout a ((hw a).mpr (Or.inl rfl))⟩, ⟨b, hout b ((hw b).mpr (Or.inr rfl))⟩,
      fun h => hab (congrArg Subtype.val h), hw⟩
  choose x y hxy hN using hnb
  have hBc : Fintype.card {b // b ∉ degTwo H} = (degTwo H)ᶜ.card := by
    rw [Fintype.card_subtype]; congr 1; ext b; simp
  have hdeg : ∀ b, (univ.filter fun v => x v = b ∨ y v = b).card ≤ K := by
    intro b
    by_cases hb : (H.neighborSet (b : Fin ℓ)).ncard ≤ K
    · refine le_trans ?_ hb
      rw [ncard_nbr, ← H.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun v => (v : Fin ℓ)) ?_
        (fun _ _ _ _ h => Subtype.ext h)
      intro v hv
      rw [mem_coe, mem_filter] at hv
      rw [mem_coe, mem_neighborFinset, H.adj_comm, hN v]
      rcases hv.2 with h | h
      · exact Or.inl (congrArg Subtype.val h.symm)
      · exact Or.inr (congrArg Subtype.val h.symm)
    · rw [Finset.filter_false_of_mem]
      · simp
      · intro v _ hv
        refine hb ((mem_goodS.mp v.2).2 b ((hN v b).mpr ?_))
        rcases hv with h | h
        · exact Or.inl (congrArg Subtype.val h.symm)
        · exact Or.inr (congrArg Subtype.val h.symm)
  let A : U → Finset {z // z ∉ P} := fun u => univ.filter fun z => ¬ J.Adj z u
  obtain ⟨φ, hφi, hφ⟩ := hn₀ n hn {b // b ∉ degTwo H} U {v // v ∈ goodS H K} {z // z ∉ P}
    (by
      have := Fintype.card_subtype_le fun b : Fin ℓ => b ∉ degTwo H
      rw [Fintype.card_fin] at this; omega)
    (by rw [hBc, Fintype.card_coe]; exact hU)
    (by
      have := Fintype.card_subtype_le fun z : Fin (2 * n - 1) => z ∉ P
      rw [Fintype.card_fin] at this; omega) x y hxy
    (fun b => by convert hdeg b) A
  obtain ⟨u₀, hu₀⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
  let ψ : Fin ℓ → Fin (2 * n - 1) := fun b => if h : b ∉ degTwo H then φ ⟨b, h⟩ else u₀
  have hψ : ∀ b (h : b ∉ degTwo H), ψ b = φ ⟨b, h⟩ := fun b h => dite_eq_left h
  obtain ⟨D, hDP, hD⟩ := display6_aux H J hHJ (degTwo H)
    (fun a ha b hb => hS (mem_degTwo.mp ha) (mem_degTwo.mp hb)) P hP ψ
    (fun b hb => by rw [hψ b hb]; exact hUP (φ _).2)
    (fun a ha b hb hab => by
      rw [hψ a ha, hψ b hb] at hab
      exact congrArg Subtype.val (hφi (Subtype.ext hab)))
  rw [Fintype.card_fin] at hD
  obtain ⟨F, hF, hD⟩ : ∃ F : Finset (Fin ℓ), (∀ v, v ∈ F ↔ v ∈ degTwo H ∧
      ∃ z, z ∉ P ∧ z ∉ D ∧ ∀ b, H.Adj v b → ¬ J.Adj z (ψ b)) ∧
      D.card + F.card + P.card + 1 ≤ ℓ := by
    refine ⟨_, fun v => ?_, hD⟩
    simp only [mem_filter]
  refine ⟨D, hDP, by omega, fun z hz => ?_⟩
  have h1 : ((goodS H K).card : ℝ) * ((cov J U z).card / (univ : Finset U).offDiag.card) - γ * n ≤
      ((univ.filter fun v => ∃ i, ¬ J.Adj (z i) (φ (x v)) ∧ ¬ J.Adj (z i) (φ (y v))).card : ℝ) := by
    have h := hφ fun i => ⟨z i, (hz i).1⟩
    simp only [A, mem_inter, mem_filter, mem_univ, true_and, Fintype.card_coe] at h
    unfold cov
    convert h
  have h3 : (univ.filter fun v => ∃ i,
      ¬ J.Adj (z i) (φ (x v)) ∧ ¬ J.Adj (z i) (φ (y v))).card ≤
      F.card := by
    refine Finset.card_le_card_of_injOn (fun v => (v : Fin ℓ)) ?_
      (fun _ _ _ _ h => Subtype.ext h)
    intro v hv
    rw [mem_coe, mem_filter] at hv
    obtain ⟨-, i, hi1, hi2⟩ := hv
    rw [mem_coe, hF]
    refine ⟨(mem_goodS.mp v.2).1, z i, (hz i).1, (hz i).2, fun b hb => ?_⟩
    rcases (hN v b).mp hb with rfl | rfl
    · rw [hψ _ (x v).2]; exact hi1
    · rw [hψ _ (y v).2]; exact hi2
  have h4 := (Nat.cast_le (α := ℝ)).mpr h3
  have h5 := (Nat.cast_le (α := ℝ)).mpr hD
  push_cast at h5
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right hs' (by positivity)) _) ?_
  refine le_trans (le_of_eq ?_) (h1.trans (h4.trans ?_))
  · congr!
  · linarith

theorem core_embeds_aux :
    ∃ γ : ℝ, 0 < γ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (ℓ : ℕ) (H : SimpleGraph (Fin ℓ)), ℓ ≤ n →
      ℓ + 1 ≤ H.edgeSet.ncard → (∀ v, 2 ≤ (H.neighborSet v).ncard) →
      H.IsIndepSet {v | (H.neighborSet v).ncard = 2} →
      (H.edgeSet.ncard : ℝ) ≤ ℓ + (1 / 5 + γ) * n →
      ∀ J : SimpleGraph (Fin (2 * n - 1)), J.CliqueFree 3 → H.IsContained Jᶜ := by
  classical
  obtain ⟨γ, hγ, hγ1⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 / 10 ^ 8 := ⟨1 / 10 ^ 8, by positivity, le_rfl⟩
  have hγ' : γ ≤ 1 / 100000000 := by norm_num at hγ1 ⊢; exact hγ1
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hγ (show 1 - γ / 2 < 1 by linarith)
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, pow_zero] at hj; linarith
    · exact h
  obtain ⟨n₁, hn₁⟩ := fail_of_core γ hγ (by linarith) j
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (1000 / γ)
  refine ⟨γ, hγ, max n₁ n₂, fun n hn ℓ H hℓn hex hd hS he J hJ => ?_⟩
  by_contra hHJ
  have hn2 : (1000 / γ : ℝ) ≤ n := hn₂.trans (by exact_mod_cast le_of_max_le_right hn)
  have hγn : 1000 ≤ γ * n := by rwa [div_le_iff₀' hγ] at hn2
  have hnbig : (1000 : ℝ) ≤ n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hγn' : γ * n ≤ 1 / 100000000 * n := mul_le_mul_of_nonneg_right hγ' (by linarith)
  obtain ⟨P, hP, hPc⟩ := J.exists_isNIndepSet_indepNum
  have hpℓ : P.card < ℓ := by
    by_contra hcon
    exact hHJ (embed_of_indep H J P hP (by rw [Fintype.card_fin]; omega))
  have h3 := lemma3_aux (V := Fin ℓ) (n := n) (by simpa using hℓn) H hd hS (by simpa using hex)
    (by
      rw [Fintype.card_fin]
      have : (8 * H.edgeSet.ncard + 1 : ℝ) ≤ 2 * n + 8 * ℓ := by linarith
      have : 8 * H.edgeSet.ncard + 1 ≤ 2 * n + 8 * ℓ := by exact_mod_cast this
      omega) J hJ hHJ
  rw [Fintype.card_fin, ← hPc] at h3
  have c1 := edge_count H hS
  have c2 := degree_count H hd
  have c3 := Finset.card_compl_add_card (degTwo H)
  rw [Fintype.card_fin] at c2 c3
  have h3' : (2 * n : ℝ) ≤ 2 * P.card + ℓ := by exact_mod_cast h3
  have hpℓ' : (P.card : ℝ) < ℓ := by exact_mod_cast hpℓ
  have hℓn' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓn
  have c1' : 2 * ((degTwo H).card : ℝ) ≤ H.edgeSet.ncard := by exact_mod_cast (by omega)
  have c2' : 3 * (ℓ : ℝ) ≤ 2 * H.edgeSet.ncard + (degTwo H).card := by exact_mod_cast c2
  have c3' : ((degTwo H)ᶜ.card : ℝ) + (degTwo H).card = ℓ := by exact_mod_cast c3
  have hh : (1 / 5 : ℝ) * n ≤ (degTwo H)ᶜ.card := by linarith
  have hB : 0 < (degTwo H)ᶜ.card := by
    have : (0 : ℝ) < (degTwo H)ᶜ.card := by linarith
    exact_mod_cast this
  exact no_fail hJ hPc hγ hγ1 hj0 hj.le hγn hℓn h3 hpℓ hh (by linarith)
    (hn₁ n (le_of_max_le_left hn) ℓ H hℓn hd hS he J hHJ P hP hB)

end Erdos1182
