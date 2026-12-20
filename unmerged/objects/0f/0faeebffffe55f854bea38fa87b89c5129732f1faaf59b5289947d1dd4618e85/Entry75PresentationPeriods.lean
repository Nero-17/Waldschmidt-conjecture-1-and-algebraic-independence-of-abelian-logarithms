import Q484.JointCrystal.Entry75PeriodShort
import Q484.JointCrystal.Entry75PeriodBilinear
import Q484.JointCrystal.Entry75ComplexFrame
import Q484.JointCrystal.CurveComplexPresentation

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module WeierstrassCurve.Affine
open scoped TensorProduct
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 9000

theorem entry75PresentationPeriods
    {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ]
    (W₀ : WeierstrassCurve.Affine K) (reference : CurvePresentation W₀ L)
    (E : WeierstrassCurve L) [E.IsElliptic] (_href : W₀.map (algebraMap K L) = E)
    (cohom : Module.End L (transportH1 E))
    (Q : Matrix (Fin 2) (Fin 2) L)
    (short : Q = traceGauge (-(E.b₂/12)) * transportCohomMatrix E E cohom * traceGauge (E.b₂/12))
    (η : ℤ × ℤ →+ ℂ) (hol : Q 0 1 = 0)
    (f : AddMonoid.End ((W₀.baseChange L).baseChange ℂ).Point) (ne : f ≠ 0)
    (hf : ∀ z, reference.exp (algebraMap L ℂ (Q 0 0)*z) = f (reference.exp z))
    (ζ : ℂ → ℂ) (error : ((W₀.baseChange L).baseChange ℂ).Point → ℂ)
    (hζ : ∀ z, reference.exp z ≠ 0 → ∀ x, ζ (z + reference.Λ x) = ζ z + η x)
    (he : ∀ z, reference.exp z ≠ 0 → reference.exp (algebraMap L ℂ (Q 0 0)*z) ≠ 0 →
      ζ (algebraMap L ℂ (Q 0 0)*z) = algebraMap L ℂ (Q 1 0)*z + algebraMap L ℂ (Q 1 1)*ζ z + error (reference.exp z))
    (sign : ℤ) (hsign : sign ≠ 0)
    (legendre : η (1,0)*reference.Λ (0,1) - η (0,1)*reference.Λ (1,0) = 2 * Real.pi * Complex.I * sign) :
    let b := Pi.basisFun ℚ (Fin 2)
    let pair := entry75PeriodBilinear E (entry75PeriodShort E) b (entry75LatticePeriods reference.Λ η)
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ,
      let u := (LinearMap.toMatrix b b).symm (X.map (Int.castRingHom ℚ))
      (∀ z, (∀ y, pair z y = 0) → z = 0) ∧
      (∀ v c, pair (1 ⊗ₜ[L] cohom v) (1 ⊗ₜ[ℚ] c) = pair (1 ⊗ₜ[L] v) (1 ⊗ₜ[ℚ] u c)) := by
  intro b pair
  obtain ⟨reg,X,hX⟩ := entry75ComplexFrame reference.exp reference.Λ η reference.hexp reference.hinj
    reference.exactness (Q.map (algebraMap L ℂ)) (by simp [hol]) f ne hf ζ error hζ he sign hsign legendre
  refine ⟨X,?_⟩
  intro u
  apply entry75PeriodBasis E (entry75PeriodShort E) b cohom u pair
  · unfold pair
    rw [entry75PeriodBilinearMatrix]
    exact reg
  · unfold pair
    apply entry75PeriodBilinearCompatible
    rw [entry75PeriodShort_matrix,← short,hX]
    congr 1
    unfold u
    rw [LinearEquiv.apply_symm_apply]
    ext i j
    simp

#print axioms entry75PresentationPeriods
end Q484.JointCrystal
