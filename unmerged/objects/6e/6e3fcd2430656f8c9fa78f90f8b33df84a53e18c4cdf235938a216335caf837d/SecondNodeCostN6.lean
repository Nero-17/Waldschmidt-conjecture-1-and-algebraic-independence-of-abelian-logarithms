import Q484.TraceFull.Cost
import Q484.Unnumbered20.NormalSecondN6
namespace Q484.Unnumbered20
open Q484.Local Q484.Readout Q484.TraceFull Q484.Quant Q484.Tensor Q484.Smooth Q484.Upper Q484.Criterion Q484.ExtensionsFull
open NumberField
open scoped NumberField
theorem secondNodeCostN6 {F : Type} [Field F] [NumberField F]
    {n m N ℓ : ℕ} (q t : ℕ) (sample : SliceArray n m N ℓ F) (height cost : ℝ)
    (env : jointEnvelope (fun z => ∃ j, readMatrix sample j = z) (height * Real.log 2))
    (hb : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * height ≤ cost)
    (ht : ∃ j : (Fin t → Row m ℓ) × (Fin t → Col n m N ℓ),
       (∏ k : Fin t, readMatrix sample (j.1 k, j.2 k)) ≠ 0) :
    discCost (shiftFraction q (fun j : (Fin t → Row m ℓ) × (Fin t → Col n m N ℓ) =>
      ∏ k : Fin t, readMatrix sample (j.1 k, j.2 k)) ht) ≤ cost := by
  have h := sample_disc_bound q t (readMatrix sample)
    (fun j : (Fin t → Row m ℓ) × (Fin t → Col n m N ℓ) =>
      ∏ k : Fin t, readMatrix sample (j.1 k, j.2 k))
    (fun z r => (z.1 r,z.2 r)) (fun _ => rfl) env ht
  rw [mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h
  exact h.trans hb
#print axioms secondNodeCostN6
end Q484.Unnumbered20