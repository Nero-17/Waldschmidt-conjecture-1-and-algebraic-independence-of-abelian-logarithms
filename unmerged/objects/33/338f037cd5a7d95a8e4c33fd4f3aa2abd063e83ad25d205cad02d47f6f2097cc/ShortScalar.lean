import Q484.HeightFull.ShortSigma
import Q484.HeightFull.ShortExp
import Q484.HeightFull.HJetComplexInv
namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk Q484.HeightGrid
variable {σ A x y ζ : ℂ → ℂ} {F : PowerSeries ℂ}
set_option maxHeartbeats 1800000

theorem shortLog_even (d : SlopeDisc σ A x y ζ ⊤) (q : ℂ) :
    shortLog σ (-q) = shortLog σ q := by
  by_cases h : q = 0
  · simp [h]
  simp [shortLog,dslope_of_ne σ h,dslope_of_ne σ (neg_ne_zero.mpr h),slope_def_field,d.zero,d.odd q trivial]

theorem shortLog_linear (d : SlopeDisc σ A x y ζ ⊤) :
    deriv (shortLog σ) 0 = 0 := by
  have h := (shortLog_analytic d).differentiableAt.hasDerivAt
  have hv : HasDerivAt (shortLog σ) (deriv (shortLog σ) 0) (-(0:ℂ)) := by simpa using h
  have hn : HasDerivAt (shortLog σ) (deriv (shortLog σ) 0 * -1) 0 := by
    apply (hv.comp 0 (hasDerivAt_id' (0:ℂ)).neg).congr_of_eventuallyEq
    exact Eventually.of_forall fun q => (shortLog_even d q).symm
  have e := h.unique hn
  linear_combination e / 2

theorem shortLog_formal (d : SlopeDisc σ A x y ζ ⊤) :
    sigmaLog (shortLaurent σ) = shortLogSeries σ := by
  ext n
  match n with
  | 0 =>
    rw [coeff_zero_eq_constantCoeff,sigmaLog_constantCoeff]
    simp [shortLogSeries,shortLog,dslope_same,d.one.deriv]
  | 1 =>
    rw [sigmaLog_linear]
    simp [shortLogSeries,shortLog_linear d]
  | n+2 =>
    rw [sigmaLog_coeff,shortLaurent,map_sub,sq,mul_assoc,coeff_succ_X_mul,coeff_succ_X_mul,
      coeff_derivative,coeff_derivative,coeff_one,ite_eq_right (by omega),zero_sub,neg_neg]
    rw [← Nat.cast_add_one (n+1), ← Nat.cast_add_one n]
    have hn : ((n+2 : ℕ) : ℂ) * ((n+1 : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    exact (div_eq_iff hn).mpr (mul_assoc _ _ _)

theorem short_sigmaSeries (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q)
    (hf : ShortSeries F (fun q => q^2*x q)) :
    ShortSeries (sigmaSeries F) (fun q => σ q / q) := by
  have he := hf.eq (shortLaurent_series d hz) (Eventually.of_forall fun _ => rfl)
  have h := shortLog_series d
  rw [← shortLog_formal d] at h
  rw [he,sigmaSeries]
  filter_upwards [h.exp (sigmaLog_constantCoeff _),short_sigma_near d,self_mem_nhdsWithin]
    with q hq hn hnq
  exact ⟨hq.1,hq.2.trans (Complex.exp_log (div_ne_zero hn hnq))⟩

theorem short_sSeries (hf : ShortSeries F (fun q => q^2*x q))
    (h0 : coeff 0 F = 1) (hy : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt x (y q) q) :
    ShortSeries (sSeries F) (fun q => (-2*x q/y q) / q) := by
  filter_upwards [hf.mul ((short_ySeries hf hy).inv (ySeries_zero F h0)),self_mem_nhdsWithin]
    with q hq hn
  change q ≠ 0 at hn
  refine ⟨hq.1,hq.2.trans ?_⟩
  by_cases h : y q = 0
  · simp [h]
  field_simp

theorem short_scalarSeries (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q)
    (hf : ShortSeries F (fun q => q^2*x q)) :
    ShortSeries (scalarSeries F) (fun q => (-2*x q/y q) / σ q) := by
  have hF : F = shortLaurent σ := hf.eq (shortLaurent_series d hz) (Eventually.of_forall fun _ => rfl)
  have h0 : coeff 0 F = 1 := by rw [hF,shortLaurent_zero]
  have hy := (short_sigma_near d).mono fun q hq => d.dx q trivial hq
  have hs := short_sSeries hf h0 hy
  have hu : coeff 0 (sigmaSeries F) = 1 := by
    rw [coeff_zero_eq_constantCoeff,sigmaSeries,hExpSeries_constant (sigmaLog_constantCoeff _)]
  filter_upwards [hs.mul ((short_sigmaSeries d hz hf).inv hu),short_sigma_near d,self_mem_nhdsWithin]
    with q hq hs' hn
  change q ≠ 0 at hn
  refine ⟨hq.1,hq.2.trans ?_⟩
  rw [inv_div,div_mul_div_cancel₀ hn]

theorem short_actual_series (d : SlopeDisc σ A x y ζ ⊤)
    (hz : ∀ᶠ q in 𝓝[≠] (0 : ℂ), HasDerivAt ζ (-x q) q)
    (hf : ShortSeries F (fun q => q^2*x q)) :
    ShortSeries (C (-2) * ySeries F) (fun q => q^3 * y q) ∧
      ShortSeries (sSeries F) (fun q => (-2*x q/y q) / q) ∧
      ShortSeries (sigmaSeries F) (fun q => σ q / q) ∧
      ShortSeries (scalarSeries F) (fun q => (-2*x q/y q) / σ q) := by
  have hF : F = shortLaurent σ := hf.eq (shortLaurent_series d hz) (Eventually.of_forall fun _ => rfl)
  have h0 : coeff 0 F = 1 := by rw [hF,shortLaurent_zero]
  have hy := (short_sigma_near d).mono fun q hq => d.dx q trivial hq
  exact ⟨short_BSeries hf hy,short_sSeries hf h0 hy,short_sigmaSeries d hz hf,
    short_scalarSeries d hz hf⟩

#print axioms short_actual_series
#print axioms short_scalarSeries
end Q484.Height
