import Q484.MixedSlots.FirstPeriodPointOrder

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy
variable {D : Type*} [AddCommGroup D]

def firstPeriodPointW (ζ : D →+ D) : D →+ D :=
  (2 : ℤ) • ζ + AddMonoidHom.id D

theorem firstPeriodPointRelations (ζ J : D →+ D)
    (cycl : ∀ x, ζ (ζ x) + ζ x + x = 0)
    (twist : ∀ x, J (ζ x) = ζ (ζ (J x))) :
    (∀ x, firstPeriodPointW ζ (firstPeriodPointW ζ x) = (-3 : ℤ) • x) ∧
    (∀ x, J (firstPeriodPointW ζ x) = -firstPeriodPointW ζ (J x)) := by
  have h (x : D) : ζ (ζ x) = -x - ζ x :=
    eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (cycl x))
  have w (x : D) : firstPeriodPointW ζ x = (2 : ℤ) • ζ x + x := rfl
  constructor
  · intro x
    rw [w,w,map_add,map_zsmul,h]
    abel
  · intro x
    rw [w,w,map_add,map_zsmul,twist,h]
    abel

theorem firstPeriodPointNative (ζ J : D →+ D)
    (cycl : ∀ x, ζ (ζ x) + ζ x + x = 0)
    (twist : ∀ x, J (ζ x) = ζ (ζ (J x)))
    (jj : ∀ x, J (J x) = -x)
    (sur25 : Function.Surjective (fun x : D => (25 : ℕ) • x))
    (sur196 : Function.Surjective (fun x : D => (196 : ℕ) • x))
    (card25 : Nat.card {x : D // (25 : ℕ) • x = 0} = 25 ^ 2)
    (card196 : Nat.card {x : D // (196 : ℕ) • x = 0} = 196 ^ 2) :
    ∀ j, Nat.card (firstPeriodPointMaps J (firstPeriodPointW ζ) j).ker =
      firstDenominator j ^ 2 := by
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  exact firstPeriodPointOrder J (firstPeriodPointW ζ) jj ww anti sur25 sur196 card25 card196

#print axioms firstPeriodPointNative
end Q484.MixedSlots
