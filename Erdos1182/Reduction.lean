import Erdos1182.Counts

/-!
# The reduction of a connected graph to a core, for Erdős problem 1182
-/

namespace Erdos1182

open SimpleGraph

lemma connected_of_map {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : G.Connected) (f : V → V') (hf : Function.Surjective f)
    (h : ∀ a b, G.Adj a b → f a = f b ∨ G'.Adj (f a) (f b)) : G'.Connected := by
  have : Nonempty V' := hG.nonempty.map f
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨p⟩ := hG.preconnected a b
  induction p with
  | nil => exact Reachable.refl _
  | cons hab _ ih =>
    refine Reachable.trans ?_ ih
    rcases h _ _ hab with e | e
    · rw [e]
    · exact e.reachable

lemma edge_remove {V : Type*} [Fintype V] (G : SimpleGraph V) (s : Set V) (F : Finset (Sym2 V))
    (hF : ∀ e ∈ F, e ∈ G.edgeSet ∧ ∃ v ∈ e, v ∉ s) :
    (G.induce s).edgeSet.ncard + F.card ≤ G.edgeSet.ncard := by
  classical
  have h2 : (((G.induce s).edgeFinset).image (Sym2.map Subtype.val)).card =
      (G.induce s).edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective), ncard_edge]
  rw [← h2, ncard_edge G, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro e he
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      induction e' with | _ a b
      simpa using he'
    · intro e he
      exact mem_edgeFinset.mpr (hF e he).1
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨v, hv, hv'⟩ := (hF e he').2
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, _, rfl⟩ := Sym2.mem_map.mp hv
    exact hv' a.2

lemma small_embeds {V : Type*} [Fintype V] {n : ℕ} (hn : 4 ≤ n) (hV : Fintype.card V ≤ 3)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3) :
    G.IsContained Jᶜ := by
  classical
  by_contra hG
  have hd : ∀ z, (J.neighborFinset z).card ≤ 2 := fun z => by
    have := degree_lt hJ hG z; omega
  let x : Fin (2 * n - 1) := ⟨0, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ insert x (J.neighborFinset x) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_insert_le x (J.neighborFinset x)
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h1
    have := hd x
    omega
  obtain ⟨z, hz⟩ : ∃ z, z ∉ insert x (J.neighborFinset x) ∪ insert y (J.neighborFinset y) := by
    by_contra hcon
    push Not at hcon
    have h0 := Finset.card_union_le (insert x (J.neighborFinset x)) (insert y (J.neighborFinset y))
    have h1 := Finset.card_insert_le x (J.neighborFinset x)
    have h2 := Finset.card_insert_le y (J.neighborFinset y)
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h0
    have := hd x
    have := hd y
    omega
  simp only [Finset.mem_union, Finset.mem_insert, mem_neighborFinset, not_or] at hy hz
  obtain ⟨hyx, hxy⟩ := hy
  obtain ⟨⟨hzx, hxz⟩, hzy, hyz⟩ := hz
  refine hG (embed_of_indep G J {x, y, z} ?_ ?_)
  · intro a ha b hb _ hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact hab.ne rfl | exact hxy hab | exact hxz hab | exact hyz hab
            | exact hxy hab.symm | exact hxz hab.symm | exact hyz hab.symm
  · rw [Finset.card_insert_of_notMem (by simp [Ne.symm hyx, Ne.symm hzx]),
      Finset.card_pair (Ne.symm hzy)]
    exact hV

lemma reduce {n : ℕ} (hn : 4 ≤ n) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (m : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = m → m ≤ n →
      G.Connected → ¬ G.IsContained Jᶜ →
      ∃ (V' : Type) (_ : Fintype V') (H : SimpleGraph V'), Fintype.card V' ≤ m ∧ H.Connected ∧
        Fintype.card V' + 1 ≤ H.edgeSet.ncard ∧ (∀ v, 2 ≤ (H.neighborSet v).ncard) ∧
        H.IsIndepSet {v | (H.neighborSet v).ncard = 2} ∧ ¬ H.IsContained Jᶜ ∧
        H.edgeSet.ncard + m ≤ G.edgeSet.ncard + Fintype.card V' := by
  classical
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ G hV hmn hG hGJ
  have hm4 : 4 ≤ m := by
    by_contra h
    exact hGJ (small_embeds hn (by omega) G J hJ)
  -- one reduction step
  have step : ∀ (s : Set V) [Fintype s] (G' : SimpleGraph s) (r : ℕ), 0 < r → Fintype.card s + r = m →
      G'.Connected → ¬ G'.IsContained Jᶜ → G'.edgeSet.ncard + r ≤ G.edgeSet.ncard →
      ∃ (V' : Type) (_ : Fintype V') (H : SimpleGraph V'), Fintype.card V' ≤ m ∧ H.Connected ∧
        Fintype.card V' + 1 ≤ H.edgeSet.ncard ∧ (∀ v, 2 ≤ (H.neighborSet v).ncard) ∧
        H.IsIndepSet {v | (H.neighborSet v).ncard = 2} ∧ ¬ H.IsContained Jᶜ ∧
        H.edgeSet.ncard + m ≤ G.edgeSet.ncard + Fintype.card V' := by
    intro s _ G' r hr hs hc hnc he
    obtain ⟨V', i, H, h1, h2, h3, h4, h5, h6, h7⟩ :=
      ih (Fintype.card s) (by omega) s G' rfl (by omega) hc hnc
    exact ⟨V', i, H, by omega, h2, h3, h4, h5, h6, by omega⟩
  have hcompl1 : ∀ x : V, Fintype.card ({x}ᶜ : Set V) + 1 = m := by
    intro x
    rw [Fintype.card_compl_set]; simp [hV]; omega
  by_cases h1 : ∃ x, (G.neighborSet x).ncard = 1
  · obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hx
    have hxy : ∀ z, G.Adj x z ↔ z = y := fun z => by rw [← mem_neighborSet, hy]; simp
    have hyx : y ≠ x := ((hxy y).mpr rfl).ne'
    refine step {x}ᶜ (G.induce {x}ᶜ) 1 one_pos (hcompl1 x) ?_
      (fun h => hGJ (lemma1a_aux (hV ▸ hmn) G J hJ x hx h)) ?_
    · refine connected_of_map hG
        (fun v => if hv : v = x then ⟨y, hyx⟩ else ⟨v, hv⟩) ?_ ?_
      · intro v; exact ⟨v, dite_eq_right v.2⟩
      · intro a b hab
        by_cases ha : a = x <;> by_cases hb : b = x
        · left; simp [ha, hb]
        · left; subst ha; simp [(hxy b).mp hab]
        · left; subst hb; simp [(hxy a).mp hab.symm]
        · right; simpa [ha, hb] using hab
    · refine edge_remove G _ {s(x, y)} ?_
      intro e he
      rw [Finset.mem_singleton] at he
      subst he
      exact ⟨(hxy y).mpr rfl, x, by simp, by simp⟩
  have hdeg : ∀ v, 2 ≤ (G.neighborSet v).ncard := by
    intro v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hV]; omega)
    have h0 := hG.preconnected.degree_pos_of_nontrivial v
    rw [← ncard_nbr] at h0
    have : ¬ (G.neighborSet v).ncard = 1 := fun h => h1 ⟨v, h⟩
    omega
  by_cases hS : G.IsIndepSet {v | (G.neighborSet v).ncard = 2}
  · refine ⟨V, inferInstance, G, hV.le, hG, ?_, hdeg, hS, hGJ, by omega⟩
    have hsum := G.sum_degrees_eq_twice_card_edges
    rw [← ncard_edge] at hsum
    by_contra hcon
    have hall : ∀ v ∈ (Finset.univ : Finset V), 2 = G.degree v := by
      refine (Finset.sum_eq_sum_iff_of_le fun v _ => ?_).mp ?_
      · rw [← ncard_nbr]; exact hdeg v
      · have : ∑ v : V, 2 ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ => by
          rw [← ncard_nbr]; exact hdeg v
        refine le_antisymm this ?_
        rw [hsum]; simp; omega
    obtain ⟨v⟩ := hG.nonempty
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (s := G.neighborSet v)
      (by have := hdeg v; omega)
    exact hS (by simp [← hall v]) (by simp [← hall w])
      (G.ne_of_adj hw) hw
  · obtain ⟨a, ha, b, hb, -, hab⟩ : ∃ a, (G.neighborSet a).ncard = 2 ∧ ∃ b,
        (G.neighborSet b).ncard = 2 ∧ a ≠ b ∧ G.Adj a b := by
      by_contra hcon
      push Not at hcon
      exact hS fun a ha b hb hne => hcon a ha b hb hne
    have other : ∀ a b, (G.neighborSet a).ncard = 2 → G.Adj a b →
        ∃ x, x ≠ b ∧ G.neighborSet a = {x, b} := by
      intro a b ha hab
      obtain ⟨p, q, hpq, hN⟩ := Set.ncard_eq_two.mp ha
      have : b ∈ G.neighborSet a := hab
      rw [hN] at this
      rcases this with rfl | rfl
      · exact ⟨q, hpq.symm, by rw [hN, Set.pair_comm]⟩
      · exact ⟨p, hpq, hN⟩
    obtain ⟨u, hub, hNa⟩ := other a b ha hab
    obtain ⟨w, hwa, hNb⟩ := other b a hb hab.symm
    have n1 : ∀ y, G.Adj a y ↔ y = u ∨ y = b := fun y => by rw [← mem_neighborSet, hNa]; simp
    have n2 : ∀ y, G.Adj b y ↔ y = w ∨ y = a := fun y => by rw [← mem_neighborSet, hNb]; simp
    have hua : u ≠ a := ((n1 u).mpr (Or.inl rfl)).ne'
    by_cases huw : u = w
    · subst huw
      refine step {a, b}ᶜ (G.induce {a, b}ᶜ) 2 two_pos ?_ ?_
        (fun h => hGJ (lemma1c_aux (hV ▸ hmn) (hV ▸ hm4) G J hJ u a b hNa hNb h)) ?_
      · rw [Fintype.card_compl_set]
        have : Fintype.card ({a, b} : Set V) = 2 := by
          rw [← Set.toFinset_card]; simp [Finset.card_pair hab.ne]
        omega
      · refine connected_of_map hG
          (fun v => if hv : v = a ∨ v = b then ⟨u, by simp [hua, hub]⟩ else
            ⟨v, by simpa using hv⟩) ?_ ?_
        · intro v; exact ⟨v, dite_eq_right (by
            have := v.2
            simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using this)⟩
        · intro c d hcd
          by_cases hc : c = a ∨ c = b <;> by_cases hd : d = a ∨ d = b
          · left; simp [hc, hd]
          · left
            have : d = u := by
              rcases hc with rfl | rfl
              · exact ((n1 d).mp hcd).resolve_right (fun h => hd (Or.inr h))
              · exact ((n2 d).mp hcd).resolve_right (fun h => hd (Or.inl h))
            subst this
            simp [hc, hua, hub]
          · left
            have : c = u := by
              rcases hd with rfl | rfl
              · exact ((n1 c).mp hcd.symm).resolve_right (fun h => hc (Or.inr h))
              · exact ((n2 c).mp hcd.symm).resolve_right (fun h => hc (Or.inl h))
            subst this
            simp [hd, hua, hub]
          · right; simpa [hc, hd] using hcd
      · have := edge_remove G {a, b}ᶜ {s(a, b), s(a, u)} ?_
        · rwa [Finset.card_pair (by simp [hub.symm, hua.symm])] at this
        · intro e he
          rw [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact ⟨hab, a, by simp, by simp⟩
          · exact ⟨(n1 u).mpr (Or.inl rfl), a, by simp, by simp⟩
    · refine step {a}ᶜ ((G ⊔ SimpleGraph.edge u b).induce {a}ᶜ) 1 one_pos (hcompl1 a) ?_
        (fun h => hGJ (lemma1b_aux (hV ▸ hmn) G J hJ u a b w huw hub hwa.symm hNa
          (by rw [hNb, Set.pair_comm]) h)) ?_
      · have hE : (G ⊔ SimpleGraph.edge u b).Adj u b :=
          Or.inr (by simp [SimpleGraph.edge_adj, hub])
        refine connected_of_map hG
          (fun v => if hv : v = a then ⟨u, hua⟩ else ⟨v, hv⟩) ?_ ?_
        · intro v; exact ⟨v, dite_eq_right v.2⟩
        · intro c d hcd
          by_cases hc : c = a <;> by_cases hd : d = a
          · left; simp [hc, hd]
          · subst hc
            rcases (n1 d).mp hcd with rfl | rfl
            · left; simp [hd]
            · right; simpa [hd] using hE
          · subst hd
            rcases (n1 c).mp hcd.symm with rfl | rfl
            · left; simp [hc]
            · right; simpa [hc] using hE.symm
          · right
            have : (G ⊔ SimpleGraph.edge u b).Adj c d := Or.inl hcd
            simpa [hc, hd] using this
      · have h2 := edge_remove (G ⊔ SimpleGraph.edge u b) {a}ᶜ {s(a, b), s(a, u)} ?_
        · rw [Finset.card_pair (by simp [hub.symm, hua.symm])] at h2
          have h3 : (G ⊔ SimpleGraph.edge u b).edgeSet.ncard ≤ G.edgeSet.ncard + 1 := by
            rw [SimpleGraph.edgeSet_sup]
            refine (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _)
            rw [SimpleGraph.edgeSet_edge_of_ne hub]
            simp
          omega
        · intro e he
          rw [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact ⟨Or.inl hab, a, by simp, by simp⟩
          · exact ⟨Or.inl ((n1 u).mpr (Or.inl rfl)), a, by simp, by simp⟩

lemma exists_core_aux {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3) (hGJ : ¬ G.IsContained Jᶜ) :
    ∃ (ℓ : ℕ) (H : SimpleGraph (Fin ℓ)), ℓ ≤ n ∧ (H.Connected ∧ ℓ + 1 ≤ H.edgeSet.ncard ∧
      (∀ v, 2 ≤ (H.neighborSet v).ncard) ∧ H.IsIndepSet {v | (H.neighborSet v).ncard = 2}) ∧
      ¬ H.IsContained Jᶜ ∧ H.edgeSet.ncard + n ≤ G.edgeSet.ncard + ℓ := by
  obtain ⟨V', i, H, h1, h2, h3, h4, h5, h6, h7⟩ :=
    reduce hn J hJ n (Fin n) G (Fintype.card_fin n) le_rfl hG hGJ
  let e := Fintype.equivFin V'
  let H' : SimpleGraph (Fin (Fintype.card V')) := H.comap e.symm
  let I : H' ≃g H := SimpleGraph.Iso.comap e.symm H
  have hE : H'.edgeSet.ncard = H.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr I.mapEdgeSet
  have hN : ∀ v, (H'.neighborSet v).ncard = (H.neighborSet (I v)).ncard := by
    intro v
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (I.mapNeighborSet v)
  refine ⟨_, H', h1, ⟨I.connected_iff.mpr h2, hE ▸ h3, fun v => hN v ▸ h4 _, ?_⟩, ?_, hE ▸ h7⟩
  · intro a ha b hb hne hab
    rw [Set.mem_ofPred_eq, hN] at ha hb
    exact h5 ha hb (fun e => hne (I.injective e)) (I.map_rel_iff.mpr hab)
  · rintro ⟨f⟩
    exact h6 ⟨f.comp I.symm.toCopy⟩

end Erdos1182
