import Q484.HeightComplex.RankRaySpecialize
import Q484.HeightComplex.RankShortEntire
import Q484.HeightComplex.SigmaShiftCleared
import Q484.HeightFull.HJetDescent

namespace Q484.HeightComplex
open Q484.Height Q484.HeightGrid PowerSeries
theorem rankRayArch {F K : Type} [NormedField F] [CharZero F] [NormedField K] [CharZero K]
    (τ : F →+* ℂ) (σ : F →+* K)
    {S A U Y ζ : ℂ → ℂ} (d : SlopeDisc S A U Y ζ ⊤) (hd : Differentiable ℂ S)
    {r t : ℂ} (hr : S r ≠ 0)
    {s : PowerSeries F} (hs : ShortSeries (PowerSeries.map τ s) (fun w => S w / w))
    {x y b : ℕ → F} {g : F} (j : HJet x y b g)
    (hv : ShortSeries (PowerSeries.map τ (hJetKernel x (b 0)))
      (fun q => Complex.log (S (r+q) / S r) - t*q))
    {u v w : ℕ → K} (j' : HJet u v w (σ g))
    (hx : σ (x 0) = u 0) (hy : σ (y 0) = v 0) (hb : σ (b 0) = w 0) (z q : K) :
    rayLeft (X * PowerSeries.map σ s) (hExpSeries (hJetKernel u (w 0))) z q =
      rayRight (X * PowerSeries.map σ s) (hExpSeries (hJetKernel u (w 0))) z q := by
  have h₀ : constantCoeff (PowerSeries.map τ (hJetKernel x (b 0))) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hJetKernel_zero,map_zero]
  have e := raySpecialize τ σ (X*s) (hExpSeries (hJetKernel x (b 0))) (by
    rw [map_mul,PowerSeries.map_X,map_hExpSeries τ _ (hJetKernel_zero _ _)]
    exact rayComplex _ _ _ _ (shortSigmaEntire hd hs) (shortShiftEntire hd hr h₀ hv)
      (sigmaShiftUnit d hd r t hr)) z q
  rw [map_mul,PowerSeries.map_X,map_hExpSeries σ _ (hJetKernel_zero _ _),
    j.kernel_map σ j' hx hy hb] at e
  exact e
#print axioms rankRayArch
end Q484.HeightComplex

