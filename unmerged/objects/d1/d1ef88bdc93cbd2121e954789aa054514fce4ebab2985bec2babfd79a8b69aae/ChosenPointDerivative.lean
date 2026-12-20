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
  have hcomp (y : Col I J → ℂ) : (p + y ∘ e) ∘ e.symm = p ∘ e.symm + y := by
    funext i
    simp
  rw [chosenPhysicalPoint,hcomp,map_add,LinearEquiv.symm_apply_apply]

theorem chosenPointDerivative [Field F] (p : Fin d → ℂ)
    (φ : F →+* ℂ) (W : Col I J → A → MvPolynomial A F)
    (b : (Fin d → ℂ) → A → ℂ)
    (hd : ∀ (u : Col I J → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (chosenPhysicalPoint e n hn Ω U.det hτ p (a • u)) j)
        (∑ s, u s * eval (b (chosenPhysicalPoint e n hn Ω U.det hτ p (t • u)))
          (MvPolynomial.map φ (W s j))) t) :
    let M := ω • ((markedIncrementMatrix row col z n hn Ω U hτ).submatrix e e)ᵀ
    ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • symbolDirections M i) j)
        (∑ s, (shearMatrix row col z *ᵥ (w ∘ e.symm)) s *
          eval (b (p + ∑ l, (t • w) l • symbolDirections M l)) (MvPolynomial.map φ (W s j))) t := by
  intro M w j
  have he (a : ℂ) : p + ∑ i, (a • w) i • symbolDirections M i =
      chosenPhysicalPoint e n hn Ω U.det hτ p (a • (shearMatrix row col z *ᵥ (w ∘ e.symm))) := by
    rw [← Matrix.mulVec_smul]
    exact chosenPointDirections e row col z n hn Ω U hτ p (a • w)
  simp_rw [he]
  exact hd _ j

#print axioms chosenPointDerivative
#print axioms chosenPointDirections
end
end Q484.HeightGrid
