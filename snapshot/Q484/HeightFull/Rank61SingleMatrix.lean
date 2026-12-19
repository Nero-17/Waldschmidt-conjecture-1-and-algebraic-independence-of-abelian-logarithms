import Q484.HeightFull.SameCurveAugment
import Q484.HeightGrid.SamplesMatrix

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Matrix
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]

def singleMatrix (M : Matrix (Col I J) (Col I J) ℂ) :
    Matrix (SingleCol I J) (SingleCol I J) ℂ :=
  LinearMap.toMatrix' {
    toFun := fun x => (M *ᵥ (x ∘ collapseCol)) ∘ selectCol
    map_add' := by
      intro x y
      change (M *ᵥ ((x ∘ collapseCol) + (y ∘ collapseCol))) ∘ selectCol = _
      rw [Matrix.mulVec_add]
      rfl
    map_smul' := by
      intro c x
      change (M *ᵥ (c • (x ∘ collapseCol))) ∘ selectCol = _
      rw [Matrix.mulVec_smul]
      rfl }

theorem singleMatrix_apply (M : Matrix (Col I J) (Col I J) ℂ)
    (x : SingleCol I J → ℂ) :
    singleMatrix M *ᵥ x = (M *ᵥ (x ∘ collapseCol)) ∘ selectCol := by
  rw [singleMatrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem singleMatrix_unit (M : Matrix (Col I J) (Col I J) ℂ)
    (hm : IsUnit M) (keep : ∀ x : SingleCol I J → ℂ,
      ((M *ᵥ (x ∘ collapseCol)) ∘ selectCol) ∘ collapseCol = M *ᵥ (x ∘ collapseCol)) :
    IsUnit (singleMatrix M) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  rw [singleMatrix_apply, singleMatrix_apply] at h
  have he := (keep x).symm.trans ((congrArg (fun v => v ∘ collapseCol) h).trans (keep y))
  have eq := Matrix.mulVec_injective_iff_isUnit.mpr hm he
  funext i
  simpa only [Function.comp_apply, collapse_select] using congrFun eq (selectCol i)

theorem singleMatrix_increment (row col : J → I) (z : MarkParam I J → ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) :
    let M := markedIncrementMatrix row col z n hn Ω U hτ
    IsUnit (singleMatrix M) ∧
      U.det • singleMatrix M = singleMatrix (samplePeriodMatrix I J U) *
        singleMatrix (shearMatrix row col z) := by
  intro M
  have hk (x : SingleCol I J → ℂ) :
      (singleMatrix (shearMatrix row col z) *ᵥ x) ∘ collapseCol =
        shearMatrix row col z *ᵥ (x ∘ collapseCol) := by
    rw [singleMatrix_apply, shearMatrix, LinearMap.toMatrix'_mulVec]
    funext i
    cases i <;> rfl
  have hd (x : SingleCol I J → ℂ) :
      (singleMatrix (samplePeriodMatrix I J U) *ᵥ x) ∘ collapseCol =
        samplePeriodMatrix I J U *ᵥ (x ∘ collapseCol) := by
    rw [singleMatrix_apply, samplePeriodMatrix_apply]
    funext i
    cases i <;> rfl
  have h (x : SingleCol I J → ℂ) :
      U.det • (M *ᵥ (x ∘ collapseCol)) =
        ((singleMatrix (samplePeriodMatrix I J U) * singleMatrix (shearMatrix row col z))
          *ᵥ x) ∘ collapseCol := by
    rw [← Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hd, hk, Matrix.mulVec_mulVec]
    rw [show U.det • M = _ from markedIncrementMatrix_eq row col z n hn Ω U hτ hU]
  constructor
  · apply singleMatrix_unit M (markedIncrementMatrix_unit row col z n hn Ω U hτ)
    intro x
    funext i
    apply mul_left_cancel₀ hτ
    exact (congrFun (h x) (selectCol (collapseCol i))).trans (by
      simp only [Function.comp_apply, collapse_select]
      exact (congrFun (h x) i).symm)
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.smul_mulVec, singleMatrix_apply]
    funext j
    simpa only [Pi.smul_apply, Function.comp_apply, collapse_select] using
      congrFun (h (Pi.single i 1)) (selectCol j)

#print axioms singleMatrix_increment
end
end Q484.HeightGrid