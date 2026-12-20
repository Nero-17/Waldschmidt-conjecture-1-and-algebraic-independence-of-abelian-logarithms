import Q484.JointCrystal.Entry75PresentationPeriods
import Q484.JointCrystal.Entry75LiftMap
import Q484.JointCrystal.Entry75ComplexLift
import Q484.JointCrystal.Entry75ZeroDerivative
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module WeierstrassCurve.Affine
open scoped TensorProduct
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 9000

theorem entry75AnalyticPeriods
    {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    (W₀ : WeierstrassCurve.Affine K) (reference : CurvePresentation W₀ L)
    (E : WeierstrassCurve L) [E.IsElliptic] (href : W₀.map (algebraMap K L) = E)
    (cohom : Module.End L (transportH1 E))
    (Q : Matrix (Fin 2) (Fin 2) L)
    (short : Q = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12))
    (α : AddMonoid.End E.toAffine.Point) (hns : ∀ n : ℤ, ∃ x, α x ≠ n • x)
    (η : ℤ × ℤ →+ ℂ) (hol : Q 0 1 = 0)
    (f : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point)
    (comm : ∀ P, f (entry75LiftMap W₀ reference E href P) = entry75LiftMap W₀ reference E href (α P))
    (h : ℂ → ℂ) (h0 : h 0 = 0) (lift : ∀ z, reference.exp (h z) = f (reference.exp z))
    (hd : ∀ z, HasDerivAt h (algebraMap L ℂ (Q 0 0)) z)
    (closed : IsClosed {z | reference.exp z = 0})
    (ζ : ℂ → ℂ) (r : ((W₀.baseChange L).baseChange ℂ).Point → ℂ)
    (hζ : ∀ z, reference.exp z ≠ 0 → ∀ x, ζ (z + reference.Λ x) = ζ z + η x)
    (diff : ∀ z, reference.exp z ≠ 0 → reference.exp (algebraMap L ℂ (Q 0 0)*z) ≠ 0 →
      HasDerivAt (fun w => ζ (algebraMap L ℂ (Q 0 0)*w) -
        (algebraMap L ℂ (Q 1 0)*w + algebraMap L ℂ (Q 1 1)*ζ w) - r (reference.exp w)) 0 z)
    (sign : ℤ) (hsign : sign ≠ 0)
    (legendre : η (1,0)*reference.Λ (0,1) - η (0,1)*reference.Λ (1,0) = 2 * Real.pi * Complex.I * sign) :
    let b := Pi.basisFun ℚ (Fin 2)
    let pair := entry75PeriodBilinear E (entry75PeriodShort E) b (entry75LatticePeriods reference.Λ η)
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ,
      let u := (LinearMap.toMatrix b b).symm (X.map (Int.castRingHom ℚ))
      (∀ z, (∀ y, pair z y = 0) → z = 0) ∧
      (∀ v c, pair (1 ⊗ₜ[L] cohom v) (1 ⊗ₜ[ℚ] c) = pair (1 ⊗ₜ[L] v) (1 ⊗ₜ[ℚ] u c)) := by
  have ne := entry75LiftNonzero W₀ reference E href α f hns comm
  have hf := entry75ComplexLift reference.exp f _ h h0 lift hd
  have ht : algebraMap L ℂ (Q 0 0) ≠ 0 := by
    intro hz
    apply ne
    apply AddMonoidHom.ext; intro y
    obtain ⟨z,rfl⟩ := reference.hexp y
    exact (hf z).symm.trans (by rw [hz,zero_mul,map_zero]; rfl)
  have count : Set.Countable {z | reference.exp z = 0} := by
    apply (Set.countable_range reference.Λ).mono
    exact fun z hz => (reference.exactness z).mp hz
  obtain ⟨error,he⟩ := entry75QuasiPrimitive reference.exp count closed _ _ _ ht ζ r diff
  exact entry75PresentationPeriods W₀ reference E href cohom Q short η hol f ne hf ζ error hζ he sign hsign legendre

#print axioms entry75AnalyticPeriods
end Q484.JointCrystal

