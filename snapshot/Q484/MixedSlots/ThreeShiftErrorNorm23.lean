import Q484.Arch.JetOperator
import Q484.MixedSlots.ThreeShiftCommonModelN6

namespace Q484.MixedSlots
open Q484.Mixed Q484.Local Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant
open Q484.TraceFull Q484.HeightGrid Q484.Upper Q484.Criterion Q484.Tensor
open Q484.Spectral Q484.Smooth Q484.Readout Real Q484.Scales Q484.Corners
open Q484.Compression Q484.General Q484.MovingCompare Q484.ChartPhysical Q484.FourierCut
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped Classical

theorem threeShiftEntryNorm23 {ι : Type} [Fintype ι] [DecidableEq ι]
    (err : Matrix ι ι ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i j, ‖err i j‖ ≤ ε / max 1 (Fintype.card ι : ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε := by
  have hp : 0 < max 1 (Fintype.card ι : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (jetMatrix_opNorm_le err (div_nonneg hε hp.le) h).trans ?_
  calc
    _ ≤ max 1 (Fintype.card ι : ℝ) * (ε / max 1 (Fintype.card ι : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hε hp.le)
    _ = ε := mul_div_cancel₀ _ hp.ne'

variable {k d m : ℕ} [NeZero (m^k)]
local notation "A₀" => (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k)))

theorem threeShiftErrorNorm23 (P : ℝ) (err : Matrix A₀ A₀ ℂ)
    (h : ∀ i j, ‖err i j‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) /
      max 1 (Fintype.card A₀ : ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ (2:ℝ)^(-(P*(smoothR m)^(2:ℝ))) :=
  threeShiftEntryNorm23 err _ (by positivity) h

#print axioms threeShiftErrorNorm23
end Q484.MixedSlots
