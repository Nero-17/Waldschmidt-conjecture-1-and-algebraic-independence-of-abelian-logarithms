import Q484.HeightFull.HJetComplexFrame
import Q484.HeightFull.ShortScalar
import Q484.HeightFull.HValueCommonLaw

namespace Q484.Height
open Q484.HeightGrid Q484.HeightDisk Filter Topology PowerSeries
set_option maxHeartbeats 2000000

theorem shortSeries_initialH (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {z : ℂ} (t : ℂ) (hs : S z ≠ 0)
    {K : Type} [NormedField K] [CharZero K] (f : K →+* ℂ)
    (F : PowerSeries K)
    (hf : ShortSeries (PowerSeries.map f F) (fun q => q^2 * Λ.weierstrassP q))
    (x y b g₂ : K)
    (hg : f g₂ = Λ.g₂)
    (hx : f x = Λ.weierstrassP z) (hy : f y = Λ.derivWeierstrassP z)
    (hb : f b = t - ζ z) :
    ShortSeries (PowerSeries.map f (initialH F x y b g₂))
      (fun q => shortFrame S (-2 * Λ.weierstrassP q / Λ.derivWeierstrassP q) q z t) := by
  have hz := (short_sigma_near d).mono dz
  have scalar := (short_actual_series d hz hf).2.2.2
  obtain ⟨jet,x0,y0,b0⟩ := initial_spec (f x) (f y) (f b) (f g₂)
  have kernel := shortSeries_logFibre_period Λ d simple zero dz t hs jet (RingHom.id ℂ)
    hg (x0.trans hx) (y0.trans hy) (b0.trans hb)
  rw [b0,PowerSeries.map_id] at kernel
  rw [initialH_map]
  exact shortSeries_frame hs (d.ds z trivial hs).continuousAt scalar kernel (hJetKernel_zero _ _)

#print axioms shortSeries_initialH
end Q484.Height
