import Q484.HeightFull.HJetComplexInv
import Q484.HeightFull.HJetComplexSeries
import Q484.HeightFull.ShortExp
import Q484.Signed.SigmaProduct

namespace Q484.Height
open Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
variable {F : PowerSeries ℂ} {f : ℂ → ℂ}

theorem ShortSeries.entire_value (h : ShortSeries F f) (hd : Differentiable ℂ f)
    (w : ℂ) : SeriesValue w F (f w) := by
  have he := h.eq (ShortSeries.taylor (hd.analyticAt 0)) (Eventually.of_forall fun _ => rfl)
  rw [he]
  have hs := Complex.hasSum_taylorSeries_on_ball
    (hd.differentiableOn (s := Metric.ball (0 : ℂ) (‖w‖ + 1)))
    (show w ∈ Metric.ball (0 : ℂ) (‖w‖ + 1) by simp [Metric.mem_ball])
  have ht : HasSum (fun n => coeff n (PowerSeries.mk fun i => iteratedDeriv i f 0 / i.factorial) * w^n) (f w) := by
    simpa only [coeff_mk,sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs
  exact ⟨ht, ht.summable.norm⟩

theorem ShortSeries.entire_pair (h : ShortSeries F f) (hd : Differentiable ℂ f)
    (w : ℂ) : SeriesValue w F (f w) ∧ SeriesValue w (derivative F) (deriv f w) := by
  exact ⟨h.entire_value hd w, (h.deriv_of (g := deriv f)
    (Eventually.of_forall fun z => (hd z).hasDerivAt)).entire_value
    (fun z => (hd.analyticAt z).deriv.differentiableAt) w⟩

theorem shortShiftEntire {S : ℂ → ℂ} {z t : ℂ} (hd : Differentiable ℂ S)
    (hs : S z ≠ 0) (h0 : constantCoeff F = 0)
    (h : ShortSeries F (fun q => Complex.log (S (z+q) / S z) - t*q)) (w : ℂ) :
    let V := fun q => S (q+z) / S z * Complex.exp (-t*q)
    SeriesValue w (hExpSeries F) (V w) ∧
      SeriesValue w (derivative (hExpSeries F)) (deriv V w) := by
  intro V
  have hnz : ∀ᶠ q in 𝓝 (0:ℂ), S (z+q) ≠ 0 := by
    have hc : ContinuousAt (fun q : ℂ => S (z+q)) 0 :=
      (hd.continuous.comp ((show Continuous (fun _ : ℂ => z) from continuous_const).add continuous_id)).continuousAt
    exact hc.eventually_ne (by simpa using hs)
  have hv : ShortSeries (hExpSeries F) V := by
    filter_upwards [h.exp h0, hnz.filter_mono nhdsWithin_le_nhds] with q hq hn
    refine ⟨hq.1,hq.2.trans ?_⟩
    change S (z+q) ≠ 0 at hn
    rw [sub_eq_add_neg,Complex.exp_add,Complex.exp_log (div_ne_zero hn hs)]
    simp only [V,add_comm q z,neg_mul]
  apply hv.entire_pair
  unfold V
  fun_prop

theorem shortSigmaEntire {S : ℂ → ℂ} (hd : Differentiable ℂ S)
    (h : ShortSeries F (fun q => S q / q)) (w : ℂ) :
    SeriesValue w (X * F) (S w) ∧ SeriesValue w (derivative (X * F)) (deriv S w) := by
  have hv : ShortSeries (X * F) S := by
    filter_upwards [ShortSeries.variableX.mul h,self_mem_nhdsWithin] with q hq hn
    change q ≠ 0 at hn
    exact ⟨hq.1,hq.2.trans (by field_simp)⟩
  exact hv.entire_pair hd w

#print axioms shortSigmaEntire
#print axioms ShortSeries.entire_pair
#print axioms shortShiftEntire
end Q484.Height

