import Q484.Crystal.TraceCount

namespace Q484.MixedSlots
open Q484.Crystal
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsSepClosed F] [CharP F 3]

theorem firstPeriodSpecialInfinite (count : TraceTorsionCount.{u} 3)
    (E : WeierstrassCurve F) [E.IsElliptic] : Infinite E.toAffine.Point := by
  constructor
  intro hf
  letI : Finite E.toAffine.Point := hf
  let k := Nat.card E.toAffine.Point
  have hc := count F E (3*k+1) (by omega) (by omega)
  have h : Nat.card {x : E.toAffine.Point // (3*k+1) • x = 0} ≤ k :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hc] at h
  nlinarith [Nat.zero_le k]

theorem firstPeriodSpecialOutside (count : TraceTorsionCount.{u} 3)
    (E : WeierstrassCurve F) [E.IsElliptic] {H : Type*} [Finite H]
    (f : H → E.toAffine.Point) : ∃ x, x ∉ Set.range f := by
  letI := firstPeriodSpecialInfinite count E
  exact (Set.finite_range f).exists_notMem

#print axioms firstPeriodSpecialInfinite
#print axioms firstPeriodSpecialOutside
end Q484.MixedSlots
