import Q484.Crystal.ExceptionNeroFirstPeriodCMGraph
import Q484.Crystal.ExceptionNeroFirstPeriodCMRoot

namespace Q484.JointCrystal
open Q484.Crystal.NeroFirstCopy WeierstrassCurve.Affine
open scoped PeriodPair

theorem entry75CMPointOne23 (W : WeierstrassCurve ℂ) [W.IsElliptic] :
    ∃ y, W.toAffine.Nonsingular 1 y := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq
    (1 + W.a₂ + W.a₄ + W.a₆ + ((W.a₁ + W.a₃)/2)^2) (by decide : 0 < (2:ℕ))
  refine ⟨v - (W.a₁ + W.a₃)/2, W.toAffine.equation_iff_nonsingular.mp ?_⟩
  rw [equation_iff]
  linear_combination hv

theorem entry75CMOne23 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair) (surj : Function.Surjective exp)
    (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (param : ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn)
    (u : ℂ) (hu : u^2 + u + 1 = 0)
    (fc : AddMonoid.End W.toAffine.Point)
    (act : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', fc (.some x y h) = .some (u*x) y h') :
    ∃ g : AddMonoid.End W.toAffine.Point, ∀ z, exp (u*z) = g (exp z) := by
  obtain ⟨rat,cube,nontriv⟩ := firstPeriodCMGraph W u hu fc act (entry75CMPointOne23 W)
  exact firstPeriodCMRational W exp L surj ker param u hu fc rat cube nontriv

#print axioms entry75CMPointOne23
#print axioms entry75CMOne23
end Q484.JointCrystal
