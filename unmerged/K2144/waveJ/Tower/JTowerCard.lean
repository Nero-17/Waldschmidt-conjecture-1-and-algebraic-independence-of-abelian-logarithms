import Q484.SignedFull.SingleTowerLift43

namespace Q484.CompareFull.Split

theorem exceptionCountOfDisjointTranslates {G V : Type} [Group G] [Fintype G]
    {R : ℝ} (except block : V → Finset G)
    (size : ∀ v, ⌊R⌋₊ ^ 40 ≤ (block v).card)
    (separate : ∀ v, ∀ x ∈ except v, ∀ y ∈ except v, ∀ a ∈ block v,
      ∀ b ∈ block v, x * a = y * b → x = y) :
    ∀ v, (except v).card * ⌊R⌋₊ ^ 40 ≤ Fintype.card G := by
  intro v
  let embed : (↥(except v) × ↥(block v)) → G := fun p => p.1.val * p.2.val
  have hinj : Function.Injective embed := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    change x.val * a.val = y.val * b.val at h
    have hx : x = y := Subtype.ext (separate v x.val x.property y.val y.property
      a.val a.property b.val b.property h)
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  have bound := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at bound
  exact (Nat.mul_le_mul_left _ (size v)).trans bound

end Q484.CompareFull.Split
