import Q484.HeightComplex.RankRayArch
import Q484.HeightFull.HValuePeriod
import Q484.HeightFull.HJetComplexPeriod
import Q484.HeightFull.ShortScalar
import Q484.HeightFull.CommonFrame

namespace Q484.Height
open PowerSeries Q484.HeightGrid Q484.HeightDisk Q484.HeightComplex
variable {F L : Type} [NormedField F] [CharZero F] [NormedField L] [CharZero L]

theorem rankRaySigmaMap (f : F →+* L) (P : PowerSeries F) :
    PowerSeries.map f (sigmaSeries P) = sigmaSeries (PowerSeries.map f P) := by
  rw [sigmaSeries,map_hExpSeries f _ (sigmaLog_constantCoeff _),series_log_map,sigmaSeries]

theorem rankRayPeriod (f : F →+* ℂ) (σ : F →+* L) (g₂ : F) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (hd : Differentiable ℂ S)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂)
    (P : PowerSeries F) (M : PowerSeries L)
    (hf : PowerSeries.map f P = shortLaurent S) (hσ : PowerSeries.map σ P = M)
    (r t : ℂ) (hr : S r ≠ 0)
    (x y b : F) (fx : f x = Λ.weierstrassP r) (fy : f y = Λ.derivWeierstrassP r)
    (fb : f b = t - ζ r)
    {u v w : ℕ → L} (jet : HJet u v w (σ g₂))
    (hx : σ x = u 0) (hy : σ y = v 0) (hb : σ b = w 0) (z q : L) :
    rayLeft (X * sigmaSeries M) (hExpSeries (hJetKernel u (w 0))) z q =
      rayRight (X * sigmaSeries M) (hExpSeries (hJetKernel u (w 0))) z q := by
  obtain ⟨j,hx₀,hy₀,hb₀⟩ := initial_spec x y b g₂
  have hv := shortSeries_logFibre_period Λ d simple zero dz t hr j f hf₂
    (by rw [hx₀,fx]) (by rw [hy₀,fy]) (by rw [hb₀,fb])
  have hs : ShortSeries (PowerSeries.map f (sigmaSeries P)) (fun w => S w / w) := by
    rw [rankRaySigmaMap,hf]
    have hζ := (short_sigma_near d).mono dz
    exact short_sigmaSeries d hζ (shortLaurent_series d hζ)
  have e := rankRayArch f σ d hd hr hs j hv jet (by rw [hx₀,hx]) (by rw [hy₀,hy])
    (by rw [hb₀,hb]) z q
  rw [rankRaySigmaMap,hσ] at e
  exact e

#print axioms rankRayPeriod
end Q484.Height

