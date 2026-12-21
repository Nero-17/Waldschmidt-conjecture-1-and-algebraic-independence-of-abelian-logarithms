import Q484.MixedSlots.FirstPeriodPointOrder

namespace Q484.MixedSlots

theorem firstPeriodPointOnto {D : Type*} [AddCommGroup D] (J w : D →+ D)
    (jj : ∀ x, J (J x) = -x) (ww : ∀ x, w (w x) = (-3 : ℤ) • x)
    (anti : ∀ x, J (w x) = -w (J x))
    (sur25 : Function.Surjective (fun x : D => (25 : ℕ) • x))
    (sur196 : Function.Surjective (fun x : D => (196 : ℕ) • x)) :
    ∀ j, Function.Surjective (firstPeriodPointMaps J w j) := by
  let A := firstPeriodPointMaps J w 0
  let B := firstPeriodPointMaps J w 2
  let C := firstPeriodPointMaps J w 3
  let E := (-13 : ℤ) • AddMonoidHom.id D - (3 : ℤ) • (w.comp J)
  have a (x : D) : A x = (-4 : ℤ) • x + (3 : ℤ) • J x := rfl
  have b (x : D) : B x = (-4 : ℤ) • x - (3 : ℤ) • J x := rfl
  have c (x : D) : C x = (-13 : ℤ) • x + (3 : ℤ) • w (J x) := rfl
  have e (x : D) : E x = (-13 : ℤ) • x - (3 : ℤ) • w (J x) := rfl
  intro j y
  fin_cases j
  · obtain ⟨x,hx⟩ := sur25 y
    refine ⟨B x, Eq.trans (show A (B x) = (25 : ℕ) • x from ?_) hx⟩
    rw [a, b, map_sub, map_zsmul, map_zsmul, jj]
    abel
  · exact ⟨y,rfl⟩
  · obtain ⟨x,hx⟩ := sur25 y
    refine ⟨A x, Eq.trans (show B (A x) = (25 : ℕ) • x from ?_) hx⟩
    rw [b, a, map_add, map_zsmul, map_zsmul, jj]
    abel
  · obtain ⟨x,hx⟩ := sur196 y
    refine ⟨E x, Eq.trans (show C (E x) = (196 : ℕ) • x from ?_) hx⟩
    simp only [e, c, map_sub, map_zsmul, anti, jj, map_neg, neg_neg, ww]
    abel

#print axioms firstPeriodPointOnto
end Q484.MixedSlots
