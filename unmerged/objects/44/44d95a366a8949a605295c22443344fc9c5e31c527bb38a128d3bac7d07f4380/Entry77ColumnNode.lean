import Q484.Katz.Entry77ColumnFullSymbol
import Q484.Katz.Entry77FullPoly
import Q484.CrystalFull.JetMatrix
import Q484.Smooth.GlobalCosetDirection
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Matrix Q484.Height.ComplexFactor
open Q484.Smooth
noncomputable section
set_option maxHeartbeats 2100000
variable {d : ℕ} (h : Fin d ≃ Letter Unit)
variable [Fintype (Col Empty Empty)] [DecidableEq (Col Empty Empty)]
variable (U Z : Frame ℂ)
def entry77ColumnNode : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  ((periodMatrix U * jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0).submatrix
    (entry77ColumnFull h) (entry77ColumnFull h))ᵀ

theorem entry77ColumnNode_action (x : Col Empty Empty → ℂ) :
    (entry77ColumnNode h U Z)ᵀ *ᵥ (x ∘ entry77ColumnFull h) =
      periodMap U (jetMap Z 0 0 x) ∘ entry77ColumnFull h := by
  rw [entry77ColumnNode,transpose_transpose]
  rw [show periodMap U (jetMap Z 0 0 x) = periodMatrix U *ᵥ (jetMatrix Z 0 0 *ᵥ x) by
    simp only [periodMatrix,jetMatrix,LinearMap.toMatrix'_mulVec]]
  rw [mulVec_mulVec]
  funext i
  exact (entry77ColumnFull h).sum_comp (fun j =>
    (periodMatrix U * jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0 :
      Matrix (Col Empty Empty) (Col Empty Empty) ℂ) (entry77ColumnFull h i) j * x j)

theorem entry77ColumnNode_direction :
    (entry77ColumnNode h U Z)ᵀ *ᵥ (jetDirection Empty Empty ℂ ∘ entry77ColumnFull h) =
      rawFrame U Z 0 ∘ entry77ColumnFull h := by
  rw [entry77ColumnNode_action,← jetDirection_image U Z 0 0]
  simp only [periodMatrix,jetMatrix,LinearMap.toMatrix'_mulVec]

theorem entry77ColumnNode_inv (hu : U.det ≠ 0) (hz : Z.det ≠ 0) :
    (entry77ColumnNode h U Z)⁻¹ =
      (((jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0)⁻¹ * (periodMatrix U)⁻¹).submatrix
        (entry77ColumnFull h) (entry77ColumnFull h))ᵀ := by
  let A := periodMatrix U * jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0
  let C := (jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0)⁻¹ * (periodMatrix U)⁻¹
  have hac : A * C = 1 := by
    unfold A C
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (jetMatrix Z (0 : MarkIndex Empty Empty → ℂ) 0), Matrix.mul_nonsing_inv _ (jetMatrix_unit Z 0 0 hz),
      Matrix.one_mul, Matrix.mul_nonsing_inv _ (periodMatrix_unit U hu)]
  apply Matrix.inv_eq_left_inv
  rw [entry77ColumnNode,← Matrix.transpose_mul]
  let e := entry77ColumnFull h
  suffices A.submatrix e e * C.submatrix e e = 1 by
    change (A.submatrix e e * C.submatrix e e)ᵀ = 1
    rw [this,Matrix.transpose_one]
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k, A (e i) (e k) * C (e k) (e j)) = _
  rw [e.sum_comp (fun k => A (e i) k * C k (e j))]
  change (A * C) (e i) (e j) = _
  simp only [hac,Matrix.one_apply,e.injective.eq_iff]
#print axioms entry77ColumnNode_inv
#print axioms entry77ColumnNode_direction
end
end Q484.Katz
