import Q484.SignedFull.PhysicalPrice
import Q484.SignedFull.PhysicalPairedBudget
import Q484.TraceFull.FloorScale
namespace Q484.HeightGrid
open Q484.Signed Q484.Upper Q484.Smooth Q484.Compression Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)



open Q484.Corners Q484.General Q484.TraceFull Q484.ExtensionsFull Q484.MovingCompare Q484.TraceNext Q484.CompareFull Q484.Quant Q484.Scales Filter Asymptotics
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
private theorem paired_room {u : ℕ} (hu : 2 ≤ u) :
    (2:ℝ)^(-((u:ℝ)^400)) + (2:ℝ)^(-((u:ℝ)^400)) + (2:ℝ)^(-((u:ℝ)^400)) ≤
      (2:ℝ)^(-((u:ℝ)^350)) := by
  have hu' : 2 ≤ (u:ℝ) := by exact_mod_cast hu
  have h₁ : 2 ≤ (u:ℝ)^350 := hu'.trans (by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ u) (show 1 ≤ 350 by decide))
  have h₂ := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ u) (show 351 ≤ 400 by decide)
  rw [show (351:ℕ)=350+1 by decide,pow_succ] at h₂
  have he : 2 + -((u:ℝ)^400) ≤ -((u:ℝ)^350) := by nlinarith
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) he
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_two] at hh
  linarith [show 0 < (2:ℝ)^(-((u:ℝ)^400)) by positivity]


end
end Q484.HeightGrid
