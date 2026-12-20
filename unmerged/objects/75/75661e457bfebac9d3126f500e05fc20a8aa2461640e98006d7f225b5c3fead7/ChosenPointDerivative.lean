import Q484.HeightFull.ChosenTransportArguments
import Q484.HeightFull.ChosenPsiHolo
namespace Q484.HeightGrid
open Q484.Crystal Q484.Height Q484.FourierCut Matrix Filter Topology MvPolynomial
open scoped Classical
noncomputable section
variable {I J A F : Type} [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (z : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hτ : U.det ≠ 0)
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

def chosenPhysicalPoint (e : Fin d ≃ Col I J) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (τ : ℂ) (hτ : τ ≠ 0)
    (p : Fin d → ℂ) (u : Col I J → ℂ) : Fin d → ℂ :=
  p + (normalizedEquiv n hn ((labelPeriodFrame Ω τ hτ).symm
    ((normalizedEquiv n hn).symm u))) ∘ e

theorem chosenPointDirections (p ξ : Fin d → ℂ) :
    let M := ω • ((markedIncrementMatrix row col z n hn Ω U hτ).submatrix e e)ᵀ
    p + ∑ i, ξ i • symbolDirections M i =
      chosenPhysicalPoint e n hn Ω U.det hτ p (shearMatrix row col z *ᵥ (ξ ∘ e.symm)) := by
  intro M
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have h := chosenTransportLabels e row col z n hn Ω U hτ ω p ξ
  simp only [div_self hω,one_smul] at h
  have hs : markedSampleShear row col z n ((normalizedEquiv n hn).symm (ξ ∘ e.symm)) =
      (normalizedEquiv n hn).symm (shearMatrix row col z *ᵥ (ξ ∘ e.symm)) := by
    apply (normalizedEquiv n hn).injective
    rw [LinearEquiv.apply_symm_apply,normalizedEquiv_apply,normalizedColumns_shear row col z n hn,
      ← normalizedEquiv_apply n hn, LinearEquiv.apply_symm_apply]
  rw [hs] at h
  apply (Equiv.arrowCongr e (Equiv.refl ℂ)).injective
  apply (normalizedEquiv n hn).symm.injective
  refine h.trans ?_
  change _ = (normalizedEquiv n hn).symm ((chosenPhysicalPoint e n hn Ω U.det hτ p _) ∘ e.symm)
  simp [chosenPhysicalPoint,Function.comp_def,Pi.add_def, ← Pi.add_apply]

#print axioms chosenPointDirections
end
end Q484.HeightGrid
