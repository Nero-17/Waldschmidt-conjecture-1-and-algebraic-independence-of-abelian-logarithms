import Q484.HeightFull.ShortScalar
import Q484.HeightFull.HJetComplexPeriod
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk Q484.HeightGrid
variable {σ A x y ζ : ℂ → ℂ} {F B K : PowerSeries ℂ}
set_option maxHeartbeats 1600000

theorem short_regular_zeta (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q)
    (hf : ShortSeries F (fun q => q^2*x q)) :
    ShortSeries (derivative (sigmaLog F)) (fun q => ζ q - q⁻¹) := by
  have slit := ((short_sigma_analytic d).dslope 0).continuousAt.eventually
    (Complex.isOpen_slitPlane.eventually_mem
      (show dslope σ 0 0 ∈ Complex.slitPlane by rw [dslope_same,d.one.deriv];simp))
  have h₁ := (shortLog_series d).deriv_of (g := fun q => ζ q - q⁻¹) (by
    filter_upwards [short_sigma_near d,slit.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with q hq hsl hn
    change q ≠ 0 at hn
    simp only [dslope_of_ne σ hn,slope_def_field,d.zero,sub_zero] at hsl
    convert (((d.ds q trivial hq).fun_div (hasDerivAt_id' q) hn).clog hsl) using 1
    field_simp
    <;> ring)
  rw [hf.eq (shortLaurent_series d hz) (Eventually.of_forall fun _ => rfl),shortLog_formal d]
  exact h₁

theorem short_b_form (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q)
    (z t : ℂ) (sz : σ z ≠ 0)
    (hf : ShortSeries F (fun q => q^2*x q))
    (hb : ShortSeries B (fun q => q^3*y q))
    (hk : ShortSeries K (fun q => Complex.log (σ (z+q) / σ z) - t*q)) :
    C 2 * (X^2*C (x z) - F) *
      (X * (derivative K - derivative (sigmaLog F) - C (-(t - ζ z))) - C 1) =
      X^3*C (y z) - B := by
  have tp : Tendsto (fun q : ℂ => z+q) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℂ => z) (𝓝 0) (𝓝 z)).add
      (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0))
  have hc := (d.ds z trivial sz).continuousAt
  have slit := tp.eventually ((hc.div_const (σ z)).eventually
    (Complex.isOpen_slitPlane.eventually_mem (by simp [sz])))
  have ne := tp.eventually (hc.eventually_ne sz)
  have hd := hk.deriv_of (g := fun q => ζ (z+q) - t) (by
    filter_upwards [slit.filter_mono nhdsWithin_le_nhds,ne.filter_mono nhdsWithin_le_nhds] with q hq hn
    have hv := (d.ds (z+q) trivial hn).comp q ((hasDerivAt_id' q).const_add z)
    convert (((hv.div_const (σ z)).clog hq).sub ((hasDerivAt_id' q).const_mul t)) using 1
    <;> (try funext w)
    <;> (try simp only [Function.comp_apply,Pi.sub_apply,id_eq])
    <;> field_simp
    <;> ring)
  have diff := ((ShortSeries.X_pow 2).mul (ShortSeries.const (x z))).sub hf
  have reg := (hd.sub (short_regular_zeta d hz hf)).sub (ShortSeries.const (-(t - ζ z)))
  apply (((ShortSeries.const 2).mul diff).mul
    ((ShortSeries.variableX.mul reg).sub (ShortSeries.const 1))).eq
    (((ShortSeries.X_pow 3).mul (ShortSeries.const (y z))).sub hb)
  filter_upwards [short_regular d z sz,self_mem_nhdsWithin,ne.filter_mono nhdsWithin_le_nhds] with q hq hn hnz
  change q ≠ 0 at hn
  have cross := d.cross trivial trivial sz hq.1 hnz
  have hs : q * (ζ (z+q)-t-(ζ q-q⁻¹)- -(t-ζ z)) - 1 = q*(ζ (z+q)-ζ z-ζ q) := by
    field_simp
    ring
  rw [hs]
  linear_combination q^3 * cross
#print axioms short_b_form
end Q484.Height





