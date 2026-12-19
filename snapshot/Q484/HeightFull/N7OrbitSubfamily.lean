import Q484.HeightFull.MarkedDeletion

namespace Q484.HeightFull
open Finset
open scoped Classical

theorem n7OrbitSubfamily {I Y B V : Type} [Fintype I] [AddCommGroup B]
    {J : I → Type} [∀ i, Fintype (J i)]
    (S : Finset Y) (proj : I ⊕ Fin 2 → Y → B)
    (inj : ∀ i, Set.InjOn (proj i) (↑S : Set Y))
    (mark : ∀ i, J i → B) (bad : V → Finset Y) (c : V → ℕ)
    (fees : ∀ v, (S ∩ bad v).card ≤ c v) :
    let keep := fun y => Q484.Height.MarkedProjection.Good
      (fun i => proj (.inl i) y) mark ∧ ∀ j, proj (.inr j) y ≠ 0
    ∀ v, let rows := S.filter (fun y => keep y ∧ y ∉ bad v);
      S.card ≤ rows.card + (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (J i) + c v) ∧
      (Fintype.card I + 2 + 2 * ∑ i, Fintype.card (J i) + c v < S.card →
        0 < (rows.card : ℝ)) := by
  classical
  intro keep v rows
  let poles : I ⊕ Fin 2 → Finset B := Sum.elim
    (fun i => insert 0 ((univ.image (mark i)) ∪ (univ.image (fun j => -mark i j))))
    (fun _ => {0})
  let hits := fun i => S.filter (fun y => proj i y ∈ poles i)
  have each : ∀ i, (hits i).card ≤ (poles i).card := by
    intro i
    apply card_le_card_of_injOn (proj i)
    · exact fun _ hy => (mem_filter.mp hy).2
    · exact fun _ hy _ hz h => inj i (mem_filter.mp hy).1 (mem_filter.mp hz).1 h
  have marked : ∀ i : I, (poles (.inl i)).card ≤ 1 + 2 * Fintype.card (J i) := by
    intro i
    let a := univ.image (mark i)
    let b := univ.image (fun j => -mark i j)
    have ha : a.card ≤ Fintype.card (J i) := card_image_le.trans_eq card_univ
    have hb : b.card ≤ Fintype.card (J i) := card_image_le.trans_eq card_univ
    change (insert 0 (a ∪ b)).card ≤ _
    have hu := card_union_le a b
    have hi := card_insert_le (0 : B) (a ∪ b)
    omega
  have count : (univ.biUnion hits).card ≤
      Fintype.card I + 2 + 2 * ∑ i, Fintype.card (J i) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun i _ => each i)).trans ?_)
    rw [Fintype.sum_sum_type]
    have h := sum_le_sum (s := univ) (fun i _ => marked i)
    simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one,
      ← Finset.mul_sum] at h
    have hp : (∑ j : Fin 2, (poles (.inr j)).card) = 2 := by simp [poles]
    rw [hp]
    omega
  have cover : S ⊆ rows ∪ ((univ.biUnion hits) ∪ (S ∩ bad v)) := by
    intro y hy
    by_cases hb : y ∈ bad v
    · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hy,hb⟩))
    by_cases hx : y ∈ univ.biUnion hits
    · exact mem_union_right _ (mem_union_left _ hx)
    have avoid (i) : proj i y ∉ poles i := fun h =>
      hx (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hy,h⟩⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hy,?_,hb⟩)
    constructor
    · intro i
      refine ⟨fun h => avoid (.inl i) (by simp [poles,h]), ?_⟩
      intro j
      constructor
      · intro h
        apply avoid (.inl i)
        change proj (.inl i) y = mark i j at h
        rw [h]
        exact mem_insert.mpr (.inr (mem_union_left _ (mem_image_of_mem (mark i) (mem_univ j))))
      · intro h
        apply avoid (.inl i)
        change proj (.inl i) y = -mark i j at h
        rw [h]
        exact mem_insert.mpr (.inr (mem_union_right _
          (mem_image_of_mem (fun k => -mark i k) (mem_univ j))))
    · intro j h
      exact avoid (.inr j) (by simp [poles,h])
  have result := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add le_rfl ((card_union_le _ _).trans (add_le_add count (fees v)))))
  refine ⟨result, fun size => ?_⟩
  have hp : 0 < rows.card := by omega
  exact_mod_cast hp

#print axioms n7OrbitSubfamily
end Q484.HeightFull
