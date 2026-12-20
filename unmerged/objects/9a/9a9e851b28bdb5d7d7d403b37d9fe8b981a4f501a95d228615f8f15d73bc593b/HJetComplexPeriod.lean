import Q484.HeightFull.HJetComplexSeries
import Q484.HeightFull.HJetComplexCubic

namespace Q484.Height
open Q484.HeightGrid Filter Topology PowerSeries

theorem shortSeries_logFibre_period (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    {z : ℂ} (t : ℂ) (hs : S z ≠ 0)
    {K : Type} [NormedField K] {x y b : ℕ → K} {g₂ : K}
    (jet : HJet x y b g₂) (f : K →+* ℂ) (hg : f g₂ = Λ.g₂)
    (x0 : f (x 0) = Λ.weierstrassP z) (y0 : f (y 0) = Λ.derivWeierstrassP z)
    (b0 : f (b 0) = t - ζ z) :
    ShortSeries (PowerSeries.map f (hJetKernel x (b 0)))
      (fun q => Complex.log (S (z+q) / S z) - t*q) := by
  have ne := (d.ds z trivial hs).continuousAt.eventually_ne hs
  refine shortSeries_logFibre_map (X := Λ.weierstrassP) (ζ := ζ) t hs
    (ne.mono fun w hw => d.ds w trivial hw) ?_ ?_ (ne.mono dz) jet f hg x0 ?_ b0
  · rw [Λ.deriv_weierstrassP]
    exact ne.mono fun w hw => d.dx w trivial hw
  · rw [Λ.deriv_weierstrassP]
    exact ne.mono fun w hw => d.dy_cubic simple (g₃ := Λ.g₃)
      (fun u hu => Λ.derivWeierstrassP_sq u (fun h => hu (zero u h))) hw
  · rw [Λ.deriv_weierstrassP]
    exact y0
#print axioms shortSeries_logFibre_period
end Q484.Height
