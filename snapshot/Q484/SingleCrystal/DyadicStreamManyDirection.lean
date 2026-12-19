import Q484.JointCrystal.ManyArithmeticBlock
import Q484.Readout.Functional
import Q484.General.MovingDirection

namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.CrystalFull Q484.Readout Q484.General Q484.Compression MvPolynomial
open scoped Classical

theorem streamManyDirection {k d : ℕ} {I V K : Type} [Field K]
    (h : Fin d ≃ Letter I) (τ : K →+* ℂ) (y : V → K) (i : Fin k → Fin d) :
    τ (eval y (C (pureCoordinates k (manyDirection I K ∘ h) i))) =
      pureCoordinates k (manyDirection I ℂ ∘ h) i := by
  rw [eval_C,pureCoordinates,pureCoordinates,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Function.comp_apply,manyDirection,Matrix.one_apply]
  split <;> simp

theorem streamCharacterUnique {N d : ℕ} [NeZero N] {K : Type} [Field K] (ζ : K)
    (χ ψ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Kˣ)
    (hχ : ∀ y z, (χ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (hψ : ∀ y z, (ψ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) :
    χ = ψ := by
  funext y
  apply MonoidHom.ext
  intro z
  exact Units.ext ((hχ y z).trans (hψ y z).symm)

#print axioms streamManyDirection
#print axioms streamCharacterUnique
end Q484.SingleCrystal
