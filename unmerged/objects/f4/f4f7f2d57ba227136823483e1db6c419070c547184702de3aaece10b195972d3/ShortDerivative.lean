import Q484.HeightFull.ShortSeries
import Q484.HeightDisk.LongUnits
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk Q484.HeightGrid
variable {F : PowerSeries ℂ} {f g : ℂ → ℂ}
set_option maxHeartbeats 1800000

theorem ShortSeries.analytic (h : ShortSeries F f) :
    HasFPowerSeriesAt (hValue F) (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff n F)) 0 := by
  apply bernardi_complex_series_at
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  have hs : Summable (fun n => ‖coeff n F * z^n‖) := by
    by_cases hn : z = 0
    · subst z
      exact summable_of_ne_finset_zero (s := {0}) (by
        intro n hn; simp [zero_pow (show n ≠ 0 by simpa using hn)])
    exact (hz hn).1
  exact ⟨hs.of_norm.hasSum,hs⟩

theorem ShortSeries.deriv_of (h : ShortSeries F f)
    (hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasDerivAt f (g z) z) :
    ShortSeries (derivative F) g := by
  have a := h.analytic
  have b := a.analyticAt
  have eq := a.eq_formalMultilinearSeries b.hasFPowerSeriesAt
  have hc (n : ℕ) : coeff n F = iteratedDeriv n (hValue F) 0 / n.factorial := by
    simpa only [FormalMultilinearSeries.coeff_ofScalars] using
      congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n) eq
  have hd (n : ℕ) : coeff n (derivative F) = iteratedDeriv n (deriv (hValue F)) 0 / n.factorial := by
    rw [coeff_derivative,hc,iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  have he : hValue F =ᶠ[𝓝[≠] 0] f := h.mono fun _ hx => hx.2
  have hloc : ∀ᶠ q in 𝓝[≠] (0 : ℂ), hValue F =ᶠ[𝓝 q] f := by
    filter_upwards [eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp he)
      |>.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hn
    filter_upwards [hq,isOpen_compl_singleton.mem_nhds hn] with x hx hne
    exact hx hne
  have hs := hasFPowerSeriesAt_iff.mp b.deriv.hasFPowerSeriesAt
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,hloc,hg] with z hz heq hg'
  simp only [zero_add,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,← hd,
    heq.deriv_eq,hg'.deriv] at hz
  have ht : HasSum (fun n => coeff n (derivative F) * z^n) (g z) :=
    hz.congr_fun fun n => mul_comm _ _
  exact ⟨ht.summable.norm,ht.tsum_eq⟩

theorem short_ySeries {x y : ℂ → ℂ}
    (hf : ShortSeries F (fun q => q^2 * x q))
    (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q) :
    ShortSeries (ySeries F) (fun q => -(q^3 * y q)/2) := by
  have hd := hf.deriv_of (g := fun q => 2*q*x q + q^2*y q) (by
    filter_upwards [hy] with q hq
    simpa only [Pi.pow_apply,Pi.mul_def,Pi.pow_def,Nat.cast_ofNat,show 2-1 = (1:ℕ) by decide,pow_one,mul_one] using
      (((hasDerivAt_id' q).pow 2).mul hq))
  have h := hf.sub ((ShortSeries.variableX.mul hd).mul (ShortSeries.const (2:ℂ)⁻¹))
  filter_upwards [h] with q hq
  exact ⟨hq.1,hq.2.trans (by ring)⟩

theorem short_BSeries {x y : ℂ → ℂ}
    (hf : ShortSeries F (fun q => q^2 * x q))
    (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q) :
    ShortSeries (C (-2) * ySeries F) (fun q => q^3 * y q) := by
  filter_upwards [(ShortSeries.const (-2)).mul (short_ySeries hf hy)] with q hq
  exact ⟨hq.1,hq.2.trans (by ring)⟩

#print axioms short_BSeries
end Q484.Height
