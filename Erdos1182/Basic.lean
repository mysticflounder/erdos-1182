import Mathlib

/-!
# Partial embeddings, and the reduction lemmas 1(a), 1(b), 1(c), 2 for Erdős problem 1182
-/

namespace Erdos1182

open SimpleGraph

variable {V W : Type*}

/-- `φ` embeds the part of `G` on `s` in the complement of `J`. -/
def PE (G : SimpleGraph V) (J : SimpleGraph W) (s : Set V) (φ : V → W) : Prop :=
  Set.InjOn φ s ∧ ∀ a ∈ s, ∀ b ∈ s, G.Adj a b → ¬ J.Adj (φ a) (φ b)

lemma PE.contained {G : SimpleGraph V} {J : SimpleGraph W} {φ : V → W}
    (h : PE G J Set.univ φ) : G.IsContained Jᶜ := by
  have hi : Function.Injective φ := Set.injOn_univ.mp h.1
  exact ⟨⟨⟨φ, fun {a b} hab => (compl_adj _ _ _).mpr
    ⟨fun e => hab.ne (hi e), h.2 a trivial b trivial hab⟩⟩, hi⟩⟩

lemma exists_PE [Nonempty W] {G : SimpleGraph V} {J : SimpleGraph W} {s : Set V}
    (h : (G.induce s).IsContained Jᶜ) : ∃ φ, PE G J s φ := by
  classical
  obtain ⟨f⟩ := h
  refine ⟨fun v => if hv : v ∈ s then f ⟨v, hv⟩ else Classical.arbitrary W, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [ha, hb, dite_eq_left] at hab
    simpa using f.injective hab
  · intro a ha b hb hab
    simp only [ha, hb, dite_eq_left]
    have : (G.induce s).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact ((compl_adj _ _ _).mp (f.toHom.map_adj this)).2

lemma PE.mono {G : SimpleGraph V} {J : SimpleGraph W} {s t : Set V} {φ : V → W}
    (h : PE G J s φ) (hts : t ⊆ s) : PE G J t φ :=
  ⟨h.1.mono hts, fun a ha b hb => h.2 a (hts ha) b (hts hb)⟩

lemma PE.extend [DecidableEq V] {G : SimpleGraph V} {J : SimpleGraph W} {s : Set V} {φ : V → W}
    (h : PE G J s φ) {x : V} (hx : x ∉ s) {z : W} (hz : ∀ a ∈ s, φ a ≠ z)
    (hb : ∀ a ∈ s, G.Adj x a → ¬ J.Adj z (φ a)) :
    PE G J (insert x s) (Function.update φ x z) := by
  have key : ∀ a ∈ s, Function.update φ x z a = φ a := fun a ha =>
    Function.update_of_ne (fun e => hx (by rwa [← e])) _ _
  constructor
  · intro a ha b hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [key b hb, Function.update_self] at hab; exact absurd hab.symm (hz b hb)
    · rw [key a ha, Function.update_self] at hab; exact absurd hab (hz a ha)
    · rw [key a ha, key b hb] at hab; exact h.1 ha hb hab
  · intro a ha b hb' hab
    rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
    · exact absurd hab (G.loopless.irrefl _)
    · rw [key b hb', Function.update_self]; exact hb b hb' hab
    · rw [key a ha, Function.update_self]; exact fun h' => hb a ha hab.symm h'.symm
    · rw [key a ha, key b hb']; exact h.2 a ha b hb' hab

lemma embed_of_indep [Fintype V] (G : SimpleGraph V) (J : SimpleGraph W) (I : Finset W)
    (hI : J.IsIndepSet (I : Set W)) (h : Fintype.card V ≤ I.card) : G.IsContained Jᶜ := by
  classical
  obtain ⟨f⟩ : Nonempty (V ↪ I) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine PE.contained (φ := fun v => (f v : W)) ⟨?_, ?_⟩
  · intro a _ b _ hab
    exact f.injective (Subtype.ext hab)
  · intro a _ b _ hab
    exact hI (f a).2 (f b).2 (fun e => hab.ne (f.injective (Subtype.ext e)))

lemma degree_lt [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W} [DecidableRel J.Adj]
    (hJ : J.CliqueFree 3) (h : ¬ G.IsContained Jᶜ) (z : W) :
    (J.neighborFinset z).card < Fintype.card V := by
  by_contra hc
  push Not at hc
  refine h (embed_of_indep G J _ ?_ hc)
  rw [coe_neighborFinset]
  exact isIndepSet_neighborSet_of_triangleFree J hJ z

/-- An independent set `I` with at least `|V| - 1` vertices and one more vertex `z` with two blue
neighbours in `I` contain a copy of a graph that has a vertex `v` with at most the two
neighbours `a`, `b`. -/
lemma embed_indep_plus [Fintype V] (G : SimpleGraph V) (J : SimpleGraph W) (I : Finset W)
    (hI : J.IsIndepSet (I : Set W)) (h : Fintype.card V ≤ I.card + 1) {z : W} (hz : z ∉ I)
    {v a b : V} (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v)
    (hN : ∀ y, G.Adj v y → y = a ∨ y = b) {r r' : W} (hr : r ∈ I) (hr' : r' ∈ I)
    (hrr : r ≠ r') (h1 : ¬ J.Adj z r) (h2 : ¬ J.Adj z r') : G.IsContained Jᶜ := by
  classical
  obtain ⟨f⟩ : Nonempty ({x // x ≠ v} ↪ I) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    omega
  let R : I := ⟨r, hr⟩
  let R' : I := ⟨r', hr'⟩
  have hRR : R ≠ R' := fun e => hrr (congrArg Subtype.val e)
  let σ₁ : Equiv.Perm I := Equiv.swap (f ⟨a, hav⟩) R
  let σ₂ : Equiv.Perm I := Equiv.swap (σ₁ (f ⟨b, hbv⟩)) R'
  have ha : σ₂ (σ₁ (f ⟨a, hav⟩)) = R := by
    have e : σ₁ (f ⟨a, hav⟩) = R := Equiv.swap_apply_left _ _
    rw [e]
    refine Equiv.swap_apply_of_ne_of_ne ?_ hRR
    rw [← e]
    intro h'
    exact hab (congrArg Subtype.val (f.injective (σ₁.injective h')))
  have hb : σ₂ (σ₁ (f ⟨b, hbv⟩)) = R' := Equiv.swap_apply_left _ _
  let φ : V → W := fun x => if hx : x = v then z else (σ₂ (σ₁ (f ⟨x, hx⟩)) : W)
  have hφ : ∀ x (hx : x ≠ v), φ x = (σ₂ (σ₁ (f ⟨x, hx⟩)) : W) := fun x hx => dite_eq_right hx
  have hpe : PE G J {v}ᶜ φ := by
    constructor
    · intro x hx y hy hxy
      rw [hφ x hx, hφ y hy] at hxy
      exact congrArg Subtype.val (f.injective (σ₁.injective (σ₂.injective (Subtype.ext hxy))))
    · intro x hx y hy hxy
      rw [hφ x hx, hφ y hy]
      refine hI (Subtype.prop _) (Subtype.prop _) fun e => hxy.ne ?_
      exact congrArg Subtype.val (f.injective (σ₁.injective (σ₂.injective (Subtype.ext e))))
  have := hpe.extend (x := v) (by simp) (z := z) ?_ ?_
  · refine PE.contained (φ := Function.update φ v z) (this.mono ?_)
    intro x _
    by_cases hx : x = v <;> simp [hx]
  · intro x hx e
    rw [hφ x hx] at e
    exact hz (e ▸ Subtype.prop _)
  · intro x hx hvx
    rcases hN x hvx with rfl | rfl
    · rw [hφ _ hav, ha]; exact h1
    · rw [hφ _ hbv, hb]; exact h2

lemma card_image_compl [Fintype V] [DecidableEq V] [DecidableEq W] (s : Finset V) (φ : V → W) :
    ((sᶜ : Finset V).image φ).card + s.card ≤ Fintype.card V := by
  have h1 := Finset.card_image_le (s := (sᶜ : Finset V)) (f := φ)
  have h2 := Finset.card_compl_add_card s
  omega

lemma lemma1a_aux [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (x : V) (hx : (G.neighborSet x).ncard = 1)
    (h : (G.induce {x}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  classical
  by_contra hG
  have hV0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hφ⟩ := exists_PE h
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hx
  have hdeg := degree_lt hJ hG (φ y)
  have hc := card_image_compl {x} φ
  rw [Finset.card_singleton] at hc
  obtain ⟨z, hz⟩ : ∃ z, z ∉ J.neighborFinset (φ y) ∪ (({x}ᶜ : Finset V).image φ) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.card_union_le (J.neighborFinset (φ y)) (({x}ᶜ : Finset V).image φ)
    rw [Finset.eq_univ_iff_forall.mpr hcon, Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.mem_union, not_or] at hz
  refine hG (PE.contained ((hφ.extend (x := x) (by simp) (z := z) ?_ ?_).mono ?_))
  · intro a ha e
    exact hz.2 (Finset.mem_image.mpr ⟨a, by simpa using ha, e⟩)
  · intro a _ hxa hza
    have : a ∈ G.neighborSet x := hxa
    rw [hy, Set.mem_singleton_iff] at this
    subst this
    exact hz.1 ((mem_neighborFinset _ _ _).mpr hza.symm)
  · intro v _
    by_cases hv : v = x <;> simp [hv]

lemma lemma1b_aux [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (u v₁ v₂ w : V) (huw : u ≠ w) (huv : u ≠ v₂) (hvw : v₁ ≠ w)
    (h₁ : G.neighborSet v₁ = {u, v₂}) (h₂ : G.neighborSet v₂ = {v₁, w})
    (h : ((G ⊔ SimpleGraph.edge u v₂).induce {v₁}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  classical
  by_contra hG
  have n1 : ∀ y, G.Adj v₁ y ↔ y = u ∨ y = v₂ := fun y => by
    rw [← mem_neighborSet, h₁]; simp
  have n2 : ∀ y, G.Adj v₂ y ↔ y = v₁ ∨ y = w := fun y => by
    rw [← mem_neighborSet, h₂]; simp
  have huv1 : u ≠ v₁ := ((n1 u).mpr (Or.inl rfl)).ne'
  have hv12 : v₁ ≠ v₂ := ((n1 v₂).mpr (Or.inr rfl)).ne
  have hv2w : v₂ ≠ w := ((n2 w).mpr (Or.inr rfl)).ne
  have hV4 : 4 ≤ Fintype.card V := by
    have := Finset.card_le_univ ({u, v₁, v₂, w} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [*]), Finset.card_insert_of_notMem (by simp [*]),
      Finset.card_insert_of_notMem (by simp [*]), Finset.card_singleton] at this
    omega
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hφ'⟩ := exists_PE h
  have hφ : PE G J {v₁}ᶜ φ := ⟨hφ'.1, fun a ha b hb hab => hφ'.2 a ha b hb (Or.inl hab)⟩
  have hbl : ¬ J.Adj (φ u) (φ v₂) :=
    hφ'.2 u huv1 v₂ hv12.symm (Or.inr (by simp [SimpleGraph.edge_adj, huv]))
  set X : Finset (Fin (2 * n - 1)) := (({v₁}ᶜ : Finset V).image φ)ᶜ with hX
  have hXc : Fintype.card V ≤ X.card := by
    have hc := card_image_compl {v₁} φ
    rw [Finset.card_singleton] at hc
    rw [hX, Finset.card_compl, Fintype.card_fin]
    omega
  have hXm : ∀ x ∈ X, ∀ a, a ≠ v₁ → φ a ≠ x := by
    intro x hx a ha e
    rw [hX, Finset.mem_compl] at hx
    exact hx (Finset.mem_image.mpr ⟨a, by simpa using ha, e⟩)
  have tri : ∀ a b c, J.Adj a b → J.Adj b c → ¬ J.Adj a c := by
    intro a b c hab hbc hac
    exact hJ _ (is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  -- blue neighbours of `v` in `X` are red to `u`
  have hBu : ∀ x ∈ X, ¬ J.Adj (φ v₂) x → J.Adj (φ u) x := by
    intro x hx hvx
    by_contra hux
    refine hG (PE.contained ((hφ.extend (x := v₁) (by simp) (z := x)
      (fun a ha => hXm x hx a ha) ?_).mono ?_))
    · intro a _ hva
      rcases (n1 a).mp hva with rfl | rfl
      · exact fun h => hux h.symm
      · exact fun h => hvx h.symm
    · intro v _; by_cases hv : v = v₁ <;> simp [hv]
  have hBw : ∀ x ∈ X, ¬ J.Adj (φ v₂) x → J.Adj (φ w) x := by
    intro x hx hvx
    by_contra hwx
    have h1 : PE G J {v₁, v₂}ᶜ φ := hφ.mono (by intro a; simp; tauto)
    have h2 := h1.extend (x := v₁) (by simp) (z := φ v₂) ?_ ?_
    · have h3 := h2.extend (x := v₂) (by simp [hv12.symm]) (z := x) ?_ ?_
      · refine hG (PE.contained (h3.mono ?_))
        intro v _; by_cases hv : v = v₁ <;> by_cases hv' : v = v₂ <;> simp [hv, hv']
      · intro a ha
        rcases ha with rfl | ha
        · rw [Function.update_self]; exact hXm x hx _ hv12.symm
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
          rw [Function.update_of_ne ha.1]; exact hXm x hx a ha.1
      · intro a _ hva
        rcases (n2 a).mp hva with rfl | rfl
        · rw [Function.update_self]; exact fun h => hvx h.symm
        · rw [Function.update_of_ne hvw.symm]; exact fun h => hwx h.symm
    · intro a ha e
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      exact ha.2 (hφ.1 ha.1 hv12.symm e)
    · intro a ha hva
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      rcases (n1 a).mp hva with rfl | rfl
      · exact fun h => hbl h.symm
      · exact absurd rfl ha.2
  have hBB : ∀ x ∈ X, ∀ y ∈ X, ¬ J.Adj (φ v₂) x → ¬ J.Adj (φ v₂) y → ¬ J.Adj x y :=
    fun x hx y hy h1 h2 => tri _ _ _ (hBu x hx h1).symm (hBu y hy h2)
  have hRR : ∀ x y, J.Adj (φ v₂) x → J.Adj (φ v₂) y → ¬ J.Adj x y :=
    fun x y h1 h2 => tri _ _ _ h1.symm h2
  -- a red neighbour of `v` with a red neighbour among the blue ones
  have hex : ∃ x₀ ∈ X, J.Adj (φ v₂) x₀ ∧ ∃ y ∈ X, ¬ J.Adj (φ v₂) y ∧ J.Adj x₀ y := by
    by_contra hcon
    push Not at hcon
    refine hG (embed_of_indep G J X ?_ hXc)
    intro x hx y hy _ hxy
    by_cases h1 : J.Adj (φ v₂) x <;> by_cases h2 : J.Adj (φ v₂) y
    · exact hRR x y h1 h2 hxy
    · exact hcon x hx h1 y hy h2 hxy
    · exact hcon y hy h2 x hx h1 hxy.symm
    · exact hBB x hx y hy h1 h2 hxy
  obtain ⟨x₀, hx₀, hvx₀, y₀, hy₀, hvy₀, hxy₀⟩ := hex
  have huniq : ∀ x ∈ X, x ≠ x₀ → J.Adj (φ v₂) x → ∀ y ∈ X, ¬ J.Adj (φ v₂) y → ¬ J.Adj x y := by
    intro x hx hne hvx y hy hvy hxy
    have hx₀u : ¬ J.Adj x₀ (φ u) := tri _ _ _ hxy₀ (hBu y₀ hy₀ hvy₀).symm
    have hxw : ¬ J.Adj x (φ w) := tri _ _ _ hxy (hBw y hy hvy).symm
    have h1 : PE G J {v₁, v₂}ᶜ φ := hφ.mono (by intro a; simp; tauto)
    have h2 := h1.extend (x := v₁) (by simp) (z := x₀) ?_ ?_
    · have h3 := h2.extend (x := v₂) (by simp [hv12.symm]) (z := x) ?_ ?_
      · refine hG (PE.contained (h3.mono ?_))
        intro v _; by_cases hv : v = v₁ <;> by_cases hv' : v = v₂ <;> simp [hv, hv']
      · intro a ha
        rcases ha with rfl | ha
        · rw [Function.update_self]; exact hne.symm
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
          rw [Function.update_of_ne ha.1]; exact hXm x hx a ha.1
      · intro a _ hva
        rcases (n2 a).mp hva with rfl | rfl
        · rw [Function.update_self]; exact hRR _ _ hvx hvx₀
        · rw [Function.update_of_ne hvw.symm]; exact hxw
    · intro a ha
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      exact hXm x₀ hx₀ a ha.1
    · intro a ha hva
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
      rcases (n1 a).mp hva with rfl | rfl
      · exact hx₀u
      · exact absurd rfl ha.2
  have hQ : J.IsIndepSet ((X.erase x₀ : Finset _) : Set (Fin (2 * n - 1))) := by
    intro x hx y hy _ hxy
    rw [Finset.mem_coe, Finset.mem_erase] at hx hy
    by_cases h1 : J.Adj (φ v₂) x <;> by_cases h2 : J.Adj (φ v₂) y
    · exact hRR x y h1 h2 hxy
    · exact huniq x hx.2 hx.1 h1 y hy.2 h2 hxy
    · exact huniq y hy.2 hy.1 h2 x hx.2 h1 hxy.symm
    · exact hBB x hx.2 y hy.2 h1 h2 hxy
  have hQc : (X.erase x₀).card + 1 = X.card := Finset.card_erase_add_one hx₀
  have hsplit := Finset.card_filter_add_card_filter_not (s := X.erase x₀)
    (fun x => J.Adj (φ v₂) x)
  have hfin : ∀ z, z ∉ X.erase x₀ → 1 < ((X.erase x₀).filter fun x => ¬ J.Adj z x).card →
      False := by
    intro z hz hc
    obtain ⟨r, hr, r', hr', hrr⟩ := Finset.one_lt_card.mp hc
    rw [Finset.mem_filter] at hr hr'
    exact hG (embed_indep_plus G J _ hQ (by omega) hz huv huv1 hv12.symm
      (fun y hy => (n1 y).mp hy) hr.1 hr'.1 hrr hr.2 hr'.2)
  rcases lt_or_ge 1 ((X.erase x₀).filter fun x => ¬ J.Adj (φ v₂) x).card with hc | hc
  · refine hfin (φ v₂) (fun hmem => ?_) hc
    exact hXm _ (Finset.mem_of_mem_erase hmem) v₂ hv12.symm rfl
  · refine hfin x₀ (Finset.notMem_erase _ _) (lt_of_lt_of_le (b := ((X.erase x₀).filter
      fun x => J.Adj (φ v₂) x).card) (by omega) (Finset.card_le_card ?_))
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hRR _ _ hvx₀ hx.2⟩

lemma lemma1c_aux [Fintype V] {n : ℕ} (hV : Fintype.card V ≤ n)
    (hV4 : 4 ≤ Fintype.card V)
    (G : SimpleGraph V) (J : SimpleGraph (Fin (2 * n - 1))) (hJ : J.CliqueFree 3)
    (u a b : V) (ha : G.neighborSet a = {u, b}) (hb : G.neighborSet b = {u, a})
    (h : (G.induce {a, b}ᶜ).IsContained Jᶜ) : G.IsContained Jᶜ := by
  classical
  by_contra hG
  have n1 : ∀ y, G.Adj a y ↔ y = u ∨ y = b := fun y => by
    rw [← mem_neighborSet, ha]; simp
  have n2 : ∀ y, G.Adj b y ↔ y = u ∨ y = a := fun y => by
    rw [← mem_neighborSet, hb]; simp
  have hua : u ≠ a := ((n1 u).mpr (Or.inl rfl)).ne'
  have hub : u ≠ b := ((n2 u).mpr (Or.inl rfl)).ne'
  have hab : a ≠ b := ((n1 b).mpr (Or.inr rfl)).ne
  have : Nonempty (Fin (2 * n - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨φ, hφ⟩ := exists_PE h
  set X : Finset (Fin (2 * n - 1)) := (({a, b}ᶜ : Finset V).image φ)ᶜ with hX
  have hXc : Fintype.card V + 1 ≤ X.card := by
    have hc := card_image_compl {a, b} φ
    rw [Finset.card_pair hab] at hc
    rw [hX, Finset.card_compl, Fintype.card_fin]
    omega
  have hXm : ∀ x ∈ X, ∀ c, c ≠ a → c ≠ b → φ c ≠ x := by
    intro x hx c hc hc' e
    rw [hX, Finset.mem_compl] at hx
    exact hx (Finset.mem_image.mpr ⟨c, by simp [hc, hc'], e⟩)
  have tri : ∀ a b c, J.Adj a b → J.Adj b c → ¬ J.Adj a c := by
    intro a b c hab hbc hac
    exact hJ _ (is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  have hBB : ∀ x ∈ X, ∀ y ∈ X, ¬ J.Adj (φ u) x → ¬ J.Adj (φ u) y → x ≠ y → J.Adj x y := by
    intro x hx y hy h1 h2 hne
    by_contra hxy
    have h2' := hφ.extend (x := a) (by simp) (z := x) ?_ ?_
    · have h3 := h2'.extend (x := b) (by simp [hab.symm]) (z := y) ?_ ?_
      · refine hG (PE.contained (h3.mono ?_))
        intro v _; by_cases hv : v = a <;> by_cases hv' : v = b <;> simp [hv, hv']
      · intro c hc
        rcases hc with rfl | hc
        · rw [Function.update_self]; exact hne
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
          rw [Function.update_of_ne hc.1]; exact hXm y hy c hc.1 hc.2
      · intro c _ hva
        rcases (n2 c).mp hva with rfl | rfl
        · rw [Function.update_of_ne hua]; exact fun h => h2 h.symm
        · rw [Function.update_self]; exact fun h => hxy h.symm
    · intro c hc
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      exact hXm x hx c hc.1 hc.2
    · intro c hc hva
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
      rcases (n1 c).mp hva with rfl | rfl
      · exact fun h => h1 h.symm
      · exact absurd rfl hc.2
  set R := X.filter fun x => J.Adj (φ u) x with hR
  set B := X.filter fun x => ¬ J.Adj (φ u) x with hB
  have hsplit : R.card + B.card = X.card :=
    Finset.card_filter_add_card_filter_not (s := X) (fun x => J.Adj (φ u) x)
  have hRi : J.IsIndepSet (R : Set (Fin (2 * n - 1))) := by
    intro x hx y hy _ hxy
    rw [Finset.mem_coe, hR, Finset.mem_filter] at hx hy
    exact tri _ _ _ hx.2.symm hy.2 hxy
  have hRc : R.card < Fintype.card V := by
    by_contra hc
    exact hG (embed_of_indep G J R hRi (not_lt.mp hc))
  have hBc : B.card < 3 := by
    by_contra hc
    obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq (not_lt.mp hc)
    refine hJ T ⟨?_, hT3⟩
    intro x hx y hy hne
    have hx := hT hx
    have hy := hT hy
    rw [hB, Finset.mem_filter] at hx hy
    exact hBB x hx.1 y hy.1 hx.2 hy.2 hne
  obtain ⟨y₁, hy₁, y₂, hy₂, hyy⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  have hle : ∀ y ∈ B, (R.filter fun r => ¬ J.Adj y r).card ≤ 1 := by
    intro y hy
    by_contra hc
    obtain ⟨r, hr, r', hr', hrr⟩ := Finset.one_lt_card.mp (not_le.mp hc)
    rw [Finset.mem_filter] at hr hr'
    refine hG (embed_indep_plus G J R hRi (by omega) (z := y) ?_ hub hua hab.symm
      (fun y hy => (n1 y).mp hy) hr.1 hr'.1 hrr hr.2 hr'.2)
    intro hyR
    rw [hB, Finset.mem_filter] at hy
    rw [hR, Finset.mem_filter] at hyR
    exact hy.2 hyR.2
  obtain ⟨r, hrR, hr⟩ : ∃ r ∈ R, r ∉ (R.filter fun r => ¬ J.Adj y₁ r) ∪
      (R.filter fun r => ¬ J.Adj y₂ r) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    have := Finset.card_union_le (R.filter fun r => ¬ J.Adj y₁ r) (R.filter fun r => ¬ J.Adj y₂ r)
    have := hle y₁ hy₁
    have := hle y₂ hy₂
    omega
  simp only [Finset.mem_union, Finset.mem_filter, hrR, true_and, not_or, not_not] at hr
  rw [hB, Finset.mem_filter] at hy₁ hy₂
  exact tri _ _ _ hr.1.symm (hBB y₁ hy₁.1 y₂ hy₂.1 hy₁.2 hy₂.2 hyy) hr.2.symm

end Erdos1182
