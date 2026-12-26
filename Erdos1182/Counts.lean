import Erdos1182.Basic

/-!
# Lemma 2, Lemma 3, display (6) and the edge counts of a core, for Erdős problem 1182
-/

namespace Erdos1182

open SimpleGraph

variable {V W : Type*}

lemma ncard_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]

lemma ncard_nbr [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

lemma edge_induce_le [Fintype V] (G : SimpleGraph V) (s : Set V) :
    (G.induce s).edgeSet.ncard ≤ G.edgeSet.ncard := by
  have := Nat.card_le_card_of_injective _ (SimpleGraph.Embedding.induce (G := G) s).mapEdgeSet.injective
  rwa [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at this

lemma lemma2_aux [Fintype W] (J : SimpleGraph W) (hJ : J.CliqueFree 3) (m : ℕ) :
    ∀ (V : Type _) [Fintype V] (M : SimpleGraph V), Fintype.card V = m →
      m + 2 * M.edgeSet.ncard ≤ Fintype.card W → M.IsContained Jᶜ := by
  classical
  induction m with
  | zero =>
    intro V _ M hV _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    exact embed_of_indep M J ∅ (by simp [SimpleGraph.IsIndepSet]) (by simp)
  | succ m ih =>
    intro V _ M hV hW
    by_contra hM
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, hx⟩ := M.exists_minimal_degree_vertex
    have hsum := M.sum_degrees_eq_twice_card_edges
    have hle : Fintype.card V * M.degree x ≤ ∑ v, M.degree v := by
      rw [← Finset.card_univ, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun v _ => hx ▸ M.minDegree_le_degree v
    rw [ncard_edge] at hW
    obtain ⟨φ, hφ⟩ := exists_PE (ih ({x}ᶜ : Set V) (M.induce {x}ᶜ) (by
      rw [Fintype.card_compl_set]; simp [hV]) (by
      have := edge_induce_le M {x}ᶜ
      rw [ncard_edge M] at this
      omega))
    have hc := card_image_compl {x} φ
    rw [Finset.card_singleton] at hc
    have hN : ((M.neighborFinset x).biUnion fun y => J.neighborFinset (φ y)).card ≤
        M.degree x * m := by
      rw [← M.card_neighborFinset_eq_degree]
      refine Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_
      have := degree_lt hJ hM (φ y)
      omega
    obtain ⟨z, hz⟩ : ∃ z, z ∉ ((M.neighborFinset x).biUnion fun y => J.neighborFinset (φ y)) ∪
        (({x}ᶜ : Finset V).image φ) := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_union_le ((M.neighborFinset x).biUnion fun y => J.neighborFinset (φ y))
        (({x}ᶜ : Finset V).image φ)
      rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ] at h1
      rw [hV] at hle hc
      nlinarith
    rw [Finset.mem_union, not_or] at hz
    refine hM (PE.contained ((hφ.extend (x := x) (by simp) (z := z) ?_ ?_).mono ?_))
    · intro a ha e
      exact hz.2 (Finset.mem_image.mpr ⟨a, by simpa using ha, e⟩)
    · intro a _ hxa hza
      exact hz.1 (Finset.mem_biUnion.mpr ⟨a, by simpa using hxa, by simpa using hza.symm⟩)
    · intro v _
      by_cases hv : v = x <;> simp [hv]

/-- The vertices of degree two. -/
noncomputable def degTwo [Fintype V] (H : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter fun v => (H.neighborSet v).ncard = 2

lemma mem_degTwo [Fintype V] {H : SimpleGraph V} {v : V} :
    v ∈ degTwo H ↔ (H.neighborSet v).ncard = 2 := by
  classical simp [degTwo]

/-- The edges inside `B` and those that meet `S`: `e(H[B]) + 2s ≤ e(H)`. -/
lemma edge_count [Fintype V] (H : SimpleGraph V)
    (hS : H.IsIndepSet {v | (H.neighborSet v).ncard = 2}) :
    (H.induce {v | v ∉ degTwo H}).edgeSet.ncard + 2 * (degTwo H).card ≤ H.edgeSet.ncard := by
  classical
  have h1 : ((degTwo H).biUnion fun v => H.incidenceFinset v).card = 2 * (degTwo H).card := by
    rw [Finset.card_biUnion, Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const,
      smul_eq_mul, mul_comm]
    · intro v hv
      rw [H.card_incidenceFinset_eq_degree, ← ncard_nbr]
      exact mem_degTwo.mp hv
    · intro v hv w hw hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      rw [mem_incidenceFinset] at he he'
      have := H.incidenceSet_inter_incidenceSet_subset hne ⟨he, he'⟩
      rw [Set.mem_singleton_iff] at this
      subst this
      exact hS (mem_degTwo.mp hv) (mem_degTwo.mp hw) hne he.1
  have h2 : (((H.induce {v | v ∉ degTwo H}).edgeFinset).image (Sym2.map Subtype.val)).card =
      (H.induce {v | v ∉ degTwo H}).edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), ncard_edge]
  rw [← h1, ← h2, ncard_edge H, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' with | _ a b
      simpa using he'
    · intro e he
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
      rw [mem_incidenceFinset] at hv
      exact mem_edgeFinset.mpr hv.1
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨v, hv, hv'⟩ := Finset.mem_biUnion.mp he'
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    rw [mem_incidenceFinset] at hv'
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv'.2
    exact a.2 hv

/-- Degree sum: `2s + 3h ≤ 2e(H)`. -/
lemma degree_count [Fintype V] (H : SimpleGraph V) (hd : ∀ v, 2 ≤ (H.neighborSet v).ncard) :
    3 * Fintype.card V ≤ 2 * H.edgeSet.ncard + (degTwo H).card := by
  classical
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [← ncard_edge] at hsum
  have : ∑ v : V, 3 ≤ ∑ v : V, (H.degree v + if v ∈ degTwo H then 1 else 0) := by
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 := hd v
    by_cases h : v ∈ degTwo H
    · rw [ite_eq_left h, ← ncard_nbr, mem_degTwo.mp h]
    · rw [ite_eq_right h, ← ncard_nbr]
      rw [mem_degTwo] at h
      omega
  rw [Finset.sum_add_distrib, hsum] at this
  simp at this
  omega

lemma lemma3_aux [Fintype V] {n : ℕ} (hn : Fintype.card V ≤ n) (H : SimpleGraph V)
    (hd : ∀ v, 2 ≤ (H.neighborSet v).ncard)
    (hS : H.IsIndepSet {v | (H.neighborSet v).ncard = 2})
    (he : Fintype.card V + 1 ≤ H.edgeSet.ncard)
    (hk : 8 * (H.edgeSet.ncard - Fintype.card V) ≤ 2 * n - 1)
    (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3) (hHJ : ¬ H.IsContained Jᶜ) :
    2 * n ≤ 2 * J.indepNum + Fintype.card V := by
  classical
  by_contra hp
  push Not at hp
  have e1 := edge_count H hS
  have e2 := degree_count H hd
  have hcard : Fintype.card {v | v ∉ degTwo H} + (degTwo H).card = Fintype.card V := by
    rw [← Finset.card_compl_add_card (degTwo H), ← Set.toFinset_card]
    congr 2
    ext v; simp
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  have hB := lemma2_aux J hJ _ {v | v ∉ degTwo H} (H.induce {v | v ∉ degTwo H}) rfl
    (by rw [Fintype.card_fin]; omega)
  have hdeg : ∀ z, (J.neighborFinset z).card ≤ J.indepNum := fun z =>
    IsIndepSet.card_le_indepNum (by
      rw [coe_neighborFinset]; exact isIndepSet_neighborSet_of_triangleFree J hJ z)
  have key : ∀ T : Finset V, T ⊆ degTwo H → ∃ φ, PE H J ({v | v ∉ degTwo H} ∪ T) φ := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using exists_PE hB
    | insert x T hx ih =>
      intro hT
      obtain ⟨φ, hφ⟩ := ih ((Finset.subset_insert _ _).trans hT)
      have hxS : x ∈ degTwo H := hT (Finset.mem_insert_self _ _)
      obtain ⟨a, b, hab, hN⟩ := Set.ncard_eq_two.mp (mem_degTwo.mp hxS)
      have hc := card_image_compl {x} φ
      rw [Finset.card_singleton] at hc
      obtain ⟨z, hz⟩ : ∃ z, z ∉ (J.neighborFinset (φ a) ∪ J.neighborFinset (φ b)) ∪
          (({x}ᶜ : Finset V).image φ) := by
        by_contra hcon
        push Not at hcon
        have h1 := Finset.card_union_le (J.neighborFinset (φ a) ∪ J.neighborFinset (φ b))
          (({x}ᶜ : Finset V).image φ)
        rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h1
        have h2 := Finset.card_union_le (J.neighborFinset (φ a)) (J.neighborFinset (φ b))
        have := hdeg (φ a)
        have := hdeg (φ b)
        omega
      simp only [Finset.mem_union, not_or] at hz
      have hx' : x ∉ ({v | v ∉ degTwo H} ∪ T : Set V) := by simp [hxS, hx]
      refine ⟨_, (hφ.extend hx' (z := z) ?_ ?_).mono ?_⟩
      · intro c hcm e
        refine hz.2 (Finset.mem_image.mpr ⟨c, ?_, e⟩)
        rw [Finset.mem_compl, Finset.mem_singleton]
        rintro rfl; exact hx' hcm
      · intro c _ hxc hzc
        have : c ∈ H.neighborSet x := hxc
        rw [hN] at this
        rcases this with rfl | rfl
        · exact hz.1.1 (by simpa using hzc.symm)
        · exact hz.1.2 (by simpa using hzc.symm)
      · intro v; simp
  obtain ⟨φ, hφ⟩ := key _ subset_rfl
  exact hHJ (hφ.mono (by intro v _; simp [em'])).contained

open Classical in
lemma display6_aux [Fintype V] [Fintype W] (H : SimpleGraph V) (J : SimpleGraph W)
    (hHJ : ¬ H.IsContained Jᶜ) (S : Finset V) (hS : H.IsIndepSet (S : Set V))
    (P : Finset W) (hP : J.IsIndepSet (P : Set W))
    (φ : V → W) (hφP : ∀ b ∉ S, φ b ∈ P) (hφ : Set.InjOn φ {b | b ∉ S}) :
    ∃ D : Finset W, Disjoint D P ∧
      D.card + (S.filter fun v =>
        ∃ z, z ∉ P ∧ z ∉ D ∧ ∀ b, H.Adj v b → ¬ J.Adj z (φ b)).card + P.card + 1
          ≤ Fintype.card V := by
  let N1 : V → Finset W := fun v =>
    Finset.univ.filter fun z => z ∉ P ∧ ∀ b, H.Adj v b → ¬ J.Adj z (φ b)
  let Q : Finset W := P \ Sᶜ.image φ
  have hPi : ∀ x ∈ P, ∀ y ∈ P, ¬ J.Adj x y := fun x hx y hy h => hP hx hy h.ne h
  have himg : Sᶜ.image φ ⊆ P := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
    exact hφP b (by simpa using hb)
  have hQc : Q.card + Sᶜ.card = P.card := by
    have h1 : (Sᶜ.image φ).card = Sᶜ.card := Finset.card_image_of_injOn (by
      intro a ha b hb h; exact hφ (by simpa using ha) (by simpa using hb) h)
    rw [← h1]; exact Finset.card_sdiff_add_card_eq_card himg
  by_cases hall : ∀ T : Finset S, T.card ≤ (T.biUnion fun v => N1 v ∪ Q).card
  · exfalso
    obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
    refine hHJ (PE.contained (φ := fun v => if h : v ∈ S then f ⟨v, h⟩ else φ v) ⟨?_, ?_⟩)
    · have aux : ∀ a (ha : a ∈ S) b, b ∉ S → f ⟨a, ha⟩ ≠ φ b := by
        intro a ha b hb e
        have := hfm ⟨a, ha⟩
        rw [e, Finset.mem_union] at this
        rcases this with h | h
        · exact (Finset.mem_filter.mp h).2.1 (hφP b hb)
        · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem _ (by simpa using hb))
      intro a _ b _ hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, ↓reduceDIte] at hab
      · exact congrArg Subtype.val (hf hab)
      · exact absurd hab (aux a ha b hb)
      · exact absurd hab.symm (aux b hb a ha)
      · exact hφ ha hb hab
    · have aux : ∀ a (ha : a ∈ S) b, b ∉ S → H.Adj a b → ¬ J.Adj (f ⟨a, ha⟩) (φ b) := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp (hfm ⟨a, ha⟩) with h | h
        · exact (Finset.mem_filter.mp h).2.2 b hab
        · exact hPi _ (Finset.mem_sdiff.mp h).1 _ (hφP b hb)
      intro a _ b _ hab
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp only [ha, hb, ↓reduceDIte]
      · exact absurd hab (hS ha hb hab.ne)
      · exact aux a ha b hb hab
      · exact fun h => aux b hb a ha hab.symm h.symm
      · exact hPi _ (hφP a ha) _ (hφP b hb)
  · push Not at hall
    obtain ⟨T, hT⟩ := hall
    let D : Finset W := T.biUnion fun v => N1 v
    have hDP : Disjoint D P := by
      rw [Finset.disjoint_left]
      intro z hz
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hv).2.1
    refine ⟨D, hDP, ?_⟩
    have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
    have hU : (D ∪ Q).card ≤ (T.biUnion fun v => N1 v ∪ Q).card := by
      refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact Finset.biUnion_mono fun v _ => Finset.subset_union_left
      · intro z hz
        obtain ⟨v, hv⟩ := hTn
        exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ hz⟩
    rw [Finset.card_union_of_disjoint (hDP.mono_right Finset.sdiff_subset)] at hU
    replace hU : D.card + Q.card ≤ _ := hU
    have hF : (S.filter fun v => ∃ z, z ∉ P ∧ z ∉ D ∧ ∀ b, H.Adj v b → ¬ J.Adj z (φ b)) ⊆
        S \ T.map (Function.Embedding.subtype _) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvS, z, hzP, hzD, hz⟩ := hv
      refine Finset.mem_sdiff.mpr ⟨hvS, fun hvT => hzD ?_⟩
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hvT
      exact Finset.mem_biUnion.mpr ⟨v', hv', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzP, hz⟩⟩
    have hF' := Finset.card_le_card hF
    have hTS : T.map (Function.Embedding.subtype _) ⊆ S := by
      intro v hv
      obtain ⟨v', _, rfl⟩ := Finset.mem_map.mp hv
      exact v'.2
    have h5 := Finset.card_sdiff_add_card_eq_card hTS
    rw [Finset.card_map] at h5
    have h6 := Finset.card_compl_add_card S
    omega

end Erdos1182
