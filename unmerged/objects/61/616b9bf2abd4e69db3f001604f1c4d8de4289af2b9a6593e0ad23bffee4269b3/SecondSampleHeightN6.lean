import Q484.ExtensionsFull.Trace
import Q484.TraceFull.Joint
import Q484.TraceFull.OriginalFrob

namespace Q484.Unnumbered20
open NumberField Q484.ExtensionsFull Q484.TraceFull Q484.Local Q484.Smooth
open Q484.Tensor Q484.Upper Q484.Quant Q484.Spectral Q484.Readout
open scoped NumberField Classical

theorem second_sample_heightN6 {F : Type} [Field F] [NumberField F] {n m N ℓ : ℕ}
    (sample : SliceArray n m N ℓ F) (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (clear : ∀ a b, IdealClears G (sample a b)) (height : ℝ)
    (h : ∀ (σ : F →ₐ[ℚ] ℂ) a b, normalizedLogNorm G / Real.log 2 +
      Real.logb 2 (max 1 ‖σ (sample a b)‖) ≤ height)
    (hH : normalizedLogNorm G / Real.log 2 ≤ height) :
    jointEnvelope (fun z => ∃ j, readMatrix sample j = z) (height * Real.log 2) ∧
    ∀ (σ : F →ₐ[ℚ] ℂ) a b, ‖σ (sample a b)‖ ≤
      Real.sqrt (Fintype.card (Row m ℓ × Col n m N ℓ)) * (2:ℝ)^height := by
  let M : Matrix (Row m ℓ) (Col n m N ℓ) F := Matrix.of fun i j => readMatrix sample (i,j)
  obtain ⟨env, bound⟩ := joint_sample M G hG (fun i j => clear _ _) height
    (fun σ i j => h σ _ _) hH
    (fun σ => WithLp.toLp 2 (fun j => σ (M j.1 j.2))) (fun _ _ _ => rfl)
  constructor
  · refine env.mono ?_ le_rfl
    rintro z ⟨⟨i,j⟩,rfl⟩
    exact ⟨i,j,rfl⟩
  · intro σ a b
    let j := (sliceCoords n m N ℓ).symm (a.1,a.2,b)
    have eq : M j.1 j.2 = sample a b := by
      change readMatrix sample j = _
      simp only [j, readMatrix, Equiv.apply_symm_apply, Prod.mk.eta]
    rw [← eq]
    exact (original_coordinate _ j).trans (bound σ)

#print axioms second_sample_heightN6
end Q484.Unnumbered20
