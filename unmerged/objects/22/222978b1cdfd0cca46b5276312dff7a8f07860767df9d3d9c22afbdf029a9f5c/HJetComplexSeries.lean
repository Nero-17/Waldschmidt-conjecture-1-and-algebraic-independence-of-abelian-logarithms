import Q484.HeightFull.HJetComplex
import Q484.HeightFull.ShortSeries
namespace Q484.Height
open Q484.HeightGrid Filter Topology PowerSeries

theorem shortSeries_logFibre {S X ζ : ℂ → ℂ} {z : ℂ} (t : ℂ) (hs : S z ≠ 0)
    (hd : ∀ᶠ w in 𝓝 z, HasDerivAt S (ζ w * S w) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w) :
    ShortSeries (hJetKernel (fun i => iteratedDeriv i X z) (t - ζ z))
      (fun q => Complex.log (S (z+q) / S z) - t*q) := by
  filter_upwards [(kernel_logFibre_sum t hs hd hz).filter_mono nhdsWithin_le_nhds] with q hq
  exact ⟨hq.summable.norm,hq.tsum_eq⟩

theorem shortSeries_logFibre_map {S X ζ : ℂ → ℂ} {z g : ℂ} (t : ℂ) (hs : S z ≠ 0)
    (hd : ∀ᶠ w in 𝓝 z, HasDerivAt S (ζ w * S w) w)
    (hx : ∀ᶠ w in 𝓝 z, HasDerivAt X (deriv X w) w)
    (hy : ∀ᶠ w in 𝓝 z, HasDerivAt (deriv X) (6 * (X w * X w) - g / 2) w)
    (hz : ∀ᶠ w in 𝓝 z, HasDerivAt ζ (-X w) w)
    {K : Type} [NormedField K] {x y b : ℕ → K} {g₂ : K}
    (jet : HJet x y b g₂) (f : K →+* ℂ) (hg : f g₂ = g)
    (x0 : f (x 0) = X z) (y0 : f (y 0) = deriv X z) (b0 : f (b 0) = t - ζ z) :
    ShortSeries (PowerSeries.map f (hJetKernel x (b 0)))
      (fun q => Complex.log (S (z+q) / S z) - t*q) := by
  subst g
  have he := jet.kernel_map f (HJet.complex_local t hx hy hz)
    (by simpa using x0) (by simpa using y0) (by simpa using b0)
  rw [he,iteratedDeriv_zero]
  exact shortSeries_logFibre t hs hd hz

#print axioms shortSeries_logFibre_map
end Q484.Height
