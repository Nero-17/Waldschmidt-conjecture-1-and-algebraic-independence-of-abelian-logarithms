import Q484.Crystal.TracePeriodPrimitive
namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 1200000
theorem entry75HalfShift {C : Type} [AddCommGroup C]
    (exp : ℂ →+ C) (Λ quasi : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (exactness : ∀ z, exp z = 0 ↔ z ∈ Set.range Λ)
    (ζ : ℂ → ℂ) (odd : ∀ z, ζ (-z) = -ζ z)
    (shift : ∀ z, exp z ≠ 0 → ∀ x, ζ (z + Λ x) = ζ z + quasi x)
    (x : ℤ × ℤ) (prim : ∀ y, y + y ≠ x) :
    quasi x = 2 * ζ (Λ x / 2) := by
  have hn : exp (-(Λ x / 2)) ≠ 0 := by
    intro h
    obtain ⟨y,hy⟩ := (exactness _).mp h
    apply prim (-y)
    apply inj
    rw [map_add,map_neg,hy]
    ring
  have h := shift _ hn x
  rw [show -(Λ x / 2) + Λ x = Λ x / 2 by ring,odd] at h
  linear_combination -h

theorem entry75HalfLegendre {C : Type} [AddCommGroup C]
    (exp : ℂ →+ C) (Λ quasi : ℤ × ℤ →+ ℂ) (inj : Function.Injective Λ)
    (exactness : ∀ z, exp z = 0 ↔ z ∈ Set.range Λ)
    (ζ : ℂ → ℂ) (odd : ∀ z, ζ (-z) = -ζ z)
    (shift : ∀ z, exp z ≠ 0 → ∀ x, ζ (z + Λ x) = ζ z + quasi x)
    (leg : ζ (Λ (0,1) / 2) * (Λ (1,0) / 2) - ζ (Λ (1,0) / 2) * (Λ (0,1) / 2) =
      Real.pi * Complex.I / 2) :
    quasi (1,0)*Λ (0,1) - quasi (0,1)*Λ (1,0) = 2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) := by
  have hh := entry75HalfShift exp Λ quasi inj exactness ζ odd shift
  rw [hh (1,0) (by intro y e; have h := congrArg Prod.fst e; change y.1+y.1=1 at h; omega),
      hh (0,1) (by intro y e; have h := congrArg Prod.snd e; change y.2+y.2=1 at h; omega)]
  push_cast
  linear_combination -4 * leg
#print axioms entry75HalfLegendre
end Q484.JointCrystal
