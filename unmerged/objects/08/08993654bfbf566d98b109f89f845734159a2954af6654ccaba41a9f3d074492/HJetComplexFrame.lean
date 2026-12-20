import Q484.HeightFull.HJetComplexPeriod
import Q484.HeightFull.ShortExp

namespace Q484.Height
open Q484.HeightGrid Filter Topology PowerSeries

theorem shortSeries_frame {S s : ℂ → ℂ} {z t : ℂ}
    {U F : PowerSeries ℂ}
    (hs : S z ≠ 0) (hd : ContinuousAt S z)
    (scalar : ShortSeries U (fun q => s q / S q))
    (jet : ShortSeries F (fun q => Complex.log (S (z+q) / S z) - t*q))
    (h0 : constantCoeff F = 0) :
    ShortSeries (U * hExpSeries F) (fun q => shortFrame S (s q) q z t) := by
  have hc : ContinuousAt (fun q => S (z+q)) 0 := by
    exact ContinuousAt.comp (f := fun q => z+q) (by simpa using hd)
      (continuousAt_const.add continuousAt_id)
  have hn := hc.eventually_ne (show S (z+0) ≠ 0 by simpa using hs)
  filter_upwards [scalar.mul (jet.exp h0),hn.filter_mono nhdsWithin_le_nhds] with q hq hne
  refine ⟨hq.1,hq.2.trans ?_⟩
  rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_log (div_ne_zero hne hs)]
  unfold shortFrame
  rw [neg_mul]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms shortSeries_frame
end Q484.Height
