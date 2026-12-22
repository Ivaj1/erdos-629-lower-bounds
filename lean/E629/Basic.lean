import Mathlib

/-! # Lower bounds for `n(k)` (Erdős Problem 629)
The definitions `IsKChoosable`, `listChromaticNumber` and `n` are copied from Formal Conjectures. -/

namespace SimpleGraph

/-- A graph `G` is `k`-choosable if for any assignment of a list of `k` colours to each vertex a proper colouring from the lists exists. -/
def IsKChoosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v, (L v).card = k) → ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v

/-- The list chromatic number. -/
noncomputable def listChromaticNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | IsKChoosable G k}

end SimpleGraph

namespace Erdos629

open Finset

/-- `n k`: the least number of vertices of a bipartite graph with list chromatic number larger than `k`. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}

variable {V : Type*} [Fintype V]

/-- Among the bad list assignments take one with the fewest colours. Then any two colours lie together in some list. -/
theorem exists_minimal_lists (G : SimpleGraph V) {k : ℕ} (h : ¬ G.IsKChoosable k) :
    ∃ L : V → Finset ℕ, (∀ v, (L v).card = k) ∧ (¬ ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v) ∧
      ∀ x ∈ univ.biUnion L, ∀ y ∈ univ.biUnion L, x ≠ y → ∃ v, x ∈ L v ∧ y ∈ L v := by
  classical
  let P : ℕ → Prop := fun m => ∃ L : V → Finset ℕ, (∀ v, (L v).card = k) ∧
    (¬ ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v) ∧ (univ.biUnion L).card = m
  have hP : ∃ m, P m := by
    unfold SimpleGraph.IsKChoosable at h
    push Not at h
    obtain ⟨L, h1, h2⟩ := h
    exact ⟨_, L, h1, by push Not; exact h2, rfl⟩
  obtain ⟨L, h1, h2, h3⟩ := Nat.find_spec hP
  refine ⟨L, h1, h2, ?_⟩
  intro x hx y hy hxy
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := fun c => if c = y then x else c
  have hlt : (univ.biUnion fun v => (L v).image f).card < Nat.find hP := by
    rw [← h3]
    apply card_lt_card
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [mem_biUnion, mem_univ, true_and, mem_image, f] at hc
      obtain ⟨v, a, ha, rfl⟩ := hc
      split_ifs
      · exact hx
      · exact mem_biUnion.2 ⟨v, mem_univ _, ha⟩
    · intro hsub
      have := hsub hy
      simp only [mem_biUnion, mem_univ, true_and, mem_image, f] at this
      obtain ⟨v, a, _, h⟩ := this
      split_ifs at h with h'
      · exact hxy h
      · exact h' h
  refine Nat.find_min hP hlt ⟨fun v => (L v).image f, ?_, ?_, rfl⟩
  · intro v
    rw [card_image_of_injOn, h1 v]
    intro a ha b hb hab
    simp only [f] at hab
    split_ifs at hab with h1 h2 h2
    · rw [h1, h2]
    · subst h1; subst hab; exact absurd ha (hno v hb)
    · subst h2; subst hab; exact absurd hb (hno v ha)
    · exact hab
  · rintro ⟨C, hC⟩
    apply h2
    have : ∀ v, ∃ a ∈ L v, f a = C v := fun v => by simpa using hC v
    choose D hD hDC using this
    refine ⟨SimpleGraph.Coloring.mk D ?_, hD⟩
    intro v w hvw he
    exact C.valid hvw (by rw [← hDC, ← hDC, he])

/-- Every set `S` of colours is blocked by a list on one of the two sides. -/
theorem blocked (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (L : V → Finset ℕ)
    (h : ¬ ∃ C : G.Coloring ℕ, ∀ v, C v ∈ L v) (S : Finset ℕ) :
    ∃ v, (c v = 0 ∧ Disjoint (L v) S) ∨ (c v ≠ 0 ∧ L v ⊆ S) := by
  classical
  by_contra hno
  push Not at hno
  have : ∀ v, ∃ a ∈ L v, (a ∈ S ↔ c v = 0) := by
    intro v
    by_cases hv : c v = 0
    · obtain ⟨a, ha, hs⟩ := not_disjoint_iff.1 ((hno v).1 hv)
      exact ⟨a, ha, by simp [hs, hv]⟩
    · obtain ⟨a, ha, hs⟩ := not_subset.1 ((hno v).2 hv)
      exact ⟨a, ha, by simp [hs, hv]⟩
  choose D hD hDS using this
  apply h
  refine ⟨SimpleGraph.Coloring.mk D ?_, hD⟩
  intro v w hvw he
  have h1 := hDS v
  have h2 := hDS w
  rw [he] at h1
  have h3 : c v = 0 ↔ c w = 0 := h1.symm.trans h2
  exact c.valid hvw (by omega)

theorem card_filter_disjoint (U T : Finset ℕ) (hT : T ⊆ U) (r : ℕ) :
    ((powersetCard r U).filter fun S => Disjoint T S).card = (U.card - T.card).choose r := by
  have : ((powersetCard r U).filter fun S => Disjoint T S) = powersetCard r (U \ T) := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c.symm⟩, b⟩
    · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨a, b⟩, c.symm⟩
  rw [this, card_powersetCard, card_sdiff_of_subset hT]

theorem card_filter_subset (U T : Finset ℕ) (hT : T ⊆ U) (r : ℕ) (hr : r ≤ U.card) :
    ((powersetCard r U).filter fun S => T ⊆ S).card = (U.card - T.card).choose (U.card - r) := by
  rw [← card_filter_disjoint U T hT]
  apply card_nbij' (fun S => U \ S) (fun S => U \ S)
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS ⊢
    exact ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hS.1.1, hS.1.2]⟩, disjoint_sdiff.mono_left hS.2⟩
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS ⊢
    exact ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hS.1.1, hS.1.2]; omega⟩, subset_sdiff.2 ⟨hT, hS.2⟩⟩
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1.1
  · intro S hS
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1.1

/-- **Main lemma.** If a bipartite graph is not `k`-choosable, then for some `q ≥ k` (the number of colours)
the number of its vertices satisfies a counting inequality for every `r ≤ q` and a covering inequality. -/
theorem main (G : SimpleGraph V) (hG : G.Colorable 2) {k : ℕ} (hk : 2 ≤ k) (h : ¬ G.IsKChoosable k) :
    ∃ q, k ≤ q ∧
      (∀ r ≤ q, 2 * q.choose r ≤ Fintype.card V * ((q - k).choose r + (q - k).choose (q - r))) ∧
      q * ((q - 1) ⌈/⌉ (k - 1)) ≤ k * Fintype.card V := by
  classical
  obtain ⟨L, h1, h2, h3⟩ := exists_minimal_lists G h
  obtain ⟨c⟩ := hG
  set U := univ.biUnion L with hU
  have hsub : ∀ v, L v ⊆ U := fun v => subset_biUnion_of_mem L (mem_univ v)
  refine ⟨U.card, ?_, ?_, ?_⟩
  · obtain ⟨v, _⟩ := blocked G c L h2 ∅
    rw [← h1 v]; exact card_le_card (hsub v)
  · have key : ∀ r ≤ U.card, U.card.choose r ≤
        ∑ v, if c v = 0 then (U.card - k).choose r else (U.card - k).choose (U.card - r) := by
      intro r hr
      calc U.card.choose r = (powersetCard r U).card := (card_powersetCard _ _).symm
        _ ≤ (univ.biUnion fun v => if c v = 0 then (powersetCard r U).filter fun S => Disjoint (L v) S
              else (powersetCard r U).filter fun S => L v ⊆ S).card := by
            apply card_le_card
            intro S hS
            obtain ⟨v, hv⟩ := blocked G c L h2 S
            refine mem_biUnion.2 ⟨v, mem_univ _, ?_⟩
            rcases hv with ⟨a, b⟩ | ⟨a, b⟩
            · rw [if_pos a]; exact mem_filter.2 ⟨hS, b⟩
            · rw [if_neg a]; exact mem_filter.2 ⟨hS, b⟩
        _ ≤ _ := card_biUnion_le
        _ = _ := by
            apply sum_congr rfl
            intro v _
            split_ifs
            · rw [card_filter_disjoint U _ (hsub v), h1]
            · rw [card_filter_subset U _ (hsub v) r hr, h1]
    intro r hr
    have a := key r hr
    have b := key (U.card - r) (Nat.sub_le _ _)
    rw [Nat.choose_symm hr, Nat.sub_sub_self hr] at b
    have e : ∀ v : V, ((if c v = 0 then (U.card - k).choose r else (U.card - k).choose (U.card - r)) +
        if c v = 0 then (U.card - k).choose (U.card - r) else (U.card - k).choose r) =
        (U.card - k).choose r + (U.card - k).choose (U.card - r) := by
      intro v
      split_ifs
      · rfl
      · exact add_comm _ _
    have s := add_le_add a b
    rw [← sum_add_distrib, sum_congr rfl fun v _ => e v] at s
    simp only [sum_const, card_univ, smul_eq_mul] at s
    omega
  · have hd : ∀ x ∈ U, (U.card - 1) ⌈/⌉ (k - 1) ≤ (univ.filter fun v => x ∈ L v).card := by
      intro x hx
      rw [ceilDiv_le_iff_le_mul (by omega)]
      calc U.card - 1 = (U.erase x).card := (card_erase_of_mem hx).symm
        _ ≤ ((univ.filter fun v => x ∈ L v).biUnion fun v => (L v).erase x).card := by
            apply card_le_card
            intro y hy
            obtain ⟨hyx, hyU⟩ := mem_erase.1 hy
            obtain ⟨v, a, b⟩ := h3 x hx y hyU hyx.symm
            exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ _, a⟩, mem_erase.2 ⟨hyx, b⟩⟩
        _ ≤ ∑ v ∈ univ.filter fun v => x ∈ L v, ((L v).erase x).card := card_biUnion_le
        _ = ∑ v ∈ univ.filter fun v => x ∈ L v, (k - 1) := by
            apply sum_congr rfl
            intro v hv
            rw [card_erase_of_mem (mem_filter.1 hv).2, h1]
        _ = _ := by simp [mul_comm]
    calc U.card * ((U.card - 1) ⌈/⌉ (k - 1)) = ∑ x ∈ U, (U.card - 1) ⌈/⌉ (k - 1) := by simp
      _ ≤ ∑ x ∈ U, (univ.filter fun v => x ∈ L v).card := sum_le_sum hd
      _ = ∑ v : V, (U.filter fun x => x ∈ L v).card := by
          simp only [card_filter]; exact sum_comm
      _ = ∑ v : V, k := by
          apply sum_congr rfl
          intro v _
          rw [filter_mem_eq_inter, inter_eq_right.2 (hsub v), h1]
      _ = _ := by simp [mul_comm]

/-- The set in the definition of `n k` is not empty: the lists are all `k`-subsets of `2k-1` colours, on both sides. -/
theorem nonempty (k : ℕ) (hk : 1 ≤ k) :
    {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ k < G.listChromaticNumber}.Nonempty := by
  classical
  let T := {S : Finset (Fin (2 * k - 1)) // S.card = k}
  let W := T × Bool
  let H : SimpleGraph W := SimpleGraph.fromRel fun a b => a.2 ≠ b.2
  have hAdj : ∀ a b : W, H.Adj a b ↔ a.2 ≠ b.2 := by
    intro a b
    simp only [H, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact h.symm
    · intro h; exact ⟨fun e => h (by rw [e]), Or.inl h⟩
  -- no colouring from the lists of size `j ≤ k`
  have hno : ∀ j ≤ k, ¬ H.IsKChoosable j := by
    intro j hj hch
    have sub : ∀ t : T, ∃ A ⊆ t.1, A.card = j := fun t => exists_subset_card_eq (by rw [t.2]; exact hj)
    choose A hA hAc using sub
    obtain ⟨C, hC⟩ := hch (fun w => (A w.1).map Fin.valEmbedding) (by intro v; simp [hAc])
    let X : Finset (Fin (2 * k - 1)) := univ.filter fun x => ∃ t : T, C (t, true) = x.val
    have hmeet : ∀ t : T, ¬ Disjoint t.1 X := by
      intro t hd
      have := hC (t, true)
      simp only [mem_map, Fin.valEmbedding_apply] at this
      obtain ⟨a, ha, hac⟩ := this
      exact disjoint_left.1 hd (hA t ha) (mem_filter.2 ⟨mem_univ _, t, hac.symm⟩)
    have hX : k ≤ X.card := by
      by_contra hlt
      have : k ≤ Xᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq this
      exact hmeet ⟨B, hBc⟩ (disjoint_left.2 fun x hx hx' => (mem_compl.1 (hB hx)) hx')
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq hX
    have := hC (⟨B, hBc⟩, false)
    simp only [mem_map, Fin.valEmbedding_apply] at this
    obtain ⟨a, ha, hac⟩ := this
    obtain ⟨t, ht⟩ := (mem_filter.1 (hB (hA ⟨B, hBc⟩ ha))).2
    exact C.valid ((hAdj (t, true) (⟨B, hBc⟩, false)).2 (by simp)) (by rw [ht, ← hac])
  have hbig : H.IsKChoosable (Fintype.card W) := by
    intro L hL
    obtain ⟨f, hf, hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective L).1 (by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp
      · calc s.card ≤ Fintype.card W := card_le_univ s
          _ = (L v).card := (hL v).symm
          _ ≤ _ := card_le_card (subset_biUnion_of_mem L hv))
    exact ⟨SimpleGraph.Coloring.mk f fun h e => H.ne_of_adj h (hf e), hf'⟩
  have hH : k < H.listChromaticNumber := by
    have hm : H.IsKChoosable H.listChromaticNumber := Nat.sInf_mem (s := {j | H.IsKChoosable j}) ⟨_, hbig⟩
    by_contra hle
    exact hno _ (not_lt.1 hle) hm
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G : SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have iso : H ≃g G := SimpleGraph.Iso.map e H
  have hiff : ∀ j, G.IsKChoosable j ↔ H.IsKChoosable j := by
    intro j
    constructor
    · intro hc L hL
      obtain ⟨C, hC⟩ := hc (fun v => L (iso.symm v)) (fun v => hL _)
      exact ⟨C.comp iso.toHom, fun v => by simpa using hC (iso v)⟩
    · intro hc L hL
      obtain ⟨C, hC⟩ := hc (fun v => L (iso v)) (fun v => hL _)
      exact ⟨C.comp iso.symm.toHom, fun v => by simpa using hC (iso.symm v)⟩
  refine ⟨Fintype.card W, G, ?_, ?_⟩
  · have : H.Colorable 2 := ⟨SimpleGraph.Coloring.mk (fun w => if w.2 then (0 : Fin 2) else 1) (by
      intro a b hab
      have := (hAdj a b).1 hab
      cases ha : a.2 <;> cases hb : b.2 <;> simp_all)⟩
    exact this.of_hom iso.symm.toHom
  · have : G.listChromaticNumber = H.listChromaticNumber := by
      unfold SimpleGraph.listChromaticNumber
      congr 1; ext j; exact hiff j
    rw [this]; exact hH

/-- Every lower bound on the solutions `t` of the two inequalities is a lower bound for `n k`. -/
theorem le_n {k N : ℕ} (hk : 2 ≤ k)
    (hN : ∀ t q, k ≤ q → (∀ r ≤ q, 2 * q.choose r ≤ t * ((q - k).choose r + (q - k).choose (q - r))) →
      q * ((q - 1) ⌈/⌉ (k - 1)) ≤ k * t → N ≤ t) : N ≤ n k := by
  apply le_csInf (nonempty k (by omega))
  rintro m ⟨G, hG, hc⟩
  have : ¬ G.IsKChoosable k := fun h => absurd (Nat.sInf_le h : G.listChromaticNumber ≤ k) (not_le.2 hc)
  obtain ⟨q, h1, h2, h3⟩ := main G hG hk this
  rw [Fintype.card_fin] at h2 h3
  exact hN m q h1 h2 h3

end Erdos629
