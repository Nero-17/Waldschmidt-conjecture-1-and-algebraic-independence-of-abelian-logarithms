import Q484.OneEquation.JetGeometry
import Q484.MixedFull.MarkedDirections
namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.OneEquation Matrix
open scoped Classical
variable {U T : Type} [Fintype U] [DecidableEq U] [DecidableEq T] [Fintype T] {d : ℕ}
local notation "ω" => (2*Real.pi*Complex.I : ℂ)
set_option maxHeartbeats 2500000

theorem mixedPeriodInverse (e : Fin d ≃ Letter (U ⊕ T)) (Ψ : Matrix U U ℂ)
    (hΨ : IsUnit Ψ.det) (z : U ⊕ T → ℂ) :
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix e e)ᵀ
    M⁻¹ * M = 1 := by
  intro M
  have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hU : IsUnit ((ω • period (T := T) Ψ ω⁻¹).det) := by
    rw [period_U _ _ hω, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,mul_one,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hω)).mul hΨ
  have hd := period_block_det e hω hU
  rw [Matrix.det_submatrix_equiv_self] at hd
  apply Matrix.nonsing_inv_mul
  unfold M
  rw [Matrix.det_transpose, Matrix.det_submatrix_equiv_self, Matrix.det_mul, jetMatrix_det, mul_one]
  exact isUnit_iff_ne_zero.mpr hd
#print axioms mixedPeriodInverse
end Q484.Mixed
