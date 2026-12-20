import Q484.Crystal.Unipotent
import Q484.General.Tensor

namespace Q484.Crystal
open Q484.General
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroPeriod {I : Type} (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0) :
    ∃ (c : I → ℂ) (z : I × Fin 5 → ℂ), ∀ i,
      c i ≠ 0 ∧ c i ^ 2 = (U i).det ∧
      fiveShears (fun j => z (i,j)) = c i • (U i)⁻¹ ∧
      fiveShears (fun j => z (i,j)) * U i = c i • (1 : M₂) := by
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (U i).det
    (show 0 < (2 : ℕ) by decide)
  have hd (i : I) : (c i • (U i)⁻¹).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, hc, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, mul_inv_cancel₀ (hu i)]
  choose z hz using fun i => fiveShears_surj _ (hd i)
  refine ⟨c, fun k => z k.1 k.2, fun i => ⟨?_, hc i, hz i, ?_⟩⟩
  · intro h
    exact hu i (by rw [← hc i, h]; norm_num)
  · change fiveShears (z i) * U i = _
    rw [hz, Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hu i))]

theorem exceptionNeroPeriodSlots {I L : Type} [Fintype I] (n : I → ℕ)
    (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0) (R : L → I → M₂) :
    ∃ (z : I × Fin 5 → ℂ) (a : ℂ), a ≠ 0 ∧
      ∀ (l : L) (x y : ∀ i, Fin (n i) → Fin 2),
      (∏ i, tensorMatrix (n i)
        (R l i * fiveShears (fun j => z (i,j)) * (R l i)⁻¹) (x i) (y i)) =
        a * ∏ i, tensorMatrix (n i) (R l i * (U i)⁻¹ * (R l i)⁻¹) (x i) (y i) := by
  obtain ⟨c,z,h⟩ := exceptionNeroPeriod U hu
  refine ⟨z, ∏ i, c i ^ n i, Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (h i).1), fun l x y => ?_⟩
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(h i).2.2.1, Matrix.mul_smul, Matrix.smul_mul, tensorMatrix_smul]
  rfl

#print axioms exceptionNeroPeriodSlots
end Q484.Crystal
