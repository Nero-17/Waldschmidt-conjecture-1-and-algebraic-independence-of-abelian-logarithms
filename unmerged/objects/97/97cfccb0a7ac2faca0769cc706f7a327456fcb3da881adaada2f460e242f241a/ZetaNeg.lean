import Q484.HeightDisk.ShortNeg
import Q484.HeightDisk.ZetaValue

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K]

theorem zetaNeg (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) (q : K) :
    longL E W T (-q) = -longL E W T q := by
  let F := longX W⁻¹ T E.b₂
  have hf : rescale (-1 : K) F = F := longX_reflect E W T hw hflow
  have hs : hValue (derivative (sigmaLog F)) (-q) =
      -hValue (derivative (sigmaLog F)) q := by
    unfold hValue
    rw [← tsum_neg]
    apply tsum_congr
    intro n
    rcases Nat.even_or_odd n with h | h
    · have hh := congrArg (coeff (n+1)) hf
      rw [coeff_rescale,(show Odd (n+1) from by rw [Nat.odd_iff]; rw [Nat.even_iff] at h; omega).neg_pow, one_pow, neg_one_mul] at hh
      have hz : coeff (n+1) F = 0 := by linear_combination -hh / 2
      simp [coeff_derivative, sigmaLog, coeff_mk, hz]
    · rw [h.neg_pow,mul_neg]
  unfold longL
  rw [inv_neg,hs]; ring

#print axioms zetaNeg
end Q484.HeightDisk

