import Q484.CrystalFull.TransportIntrinsicDisk
import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.JetManyFramesIntrinsic
import Q484.CrystalFull.TransportShortNormalized
import Q484.CrystalFull.TransportActualFiber
open Filter IsLocalRing
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype

theorem transportCrystalDisk
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H : WeierstrassCurve Ball) [H.IsElliptic] (d : Fin 5 → Ball)
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let J := jetModelFive (emb ∘ jetModelCoeffs H) (emb ∘ d)
    ∀ u : K, ‖u‖ < 1 → ∃ T, TransportLineEndpoint
      (J.c₄ * Polynomial.C (12 : K)⁻¹) (J.c₆ * Polynomial.C (216 : K)⁻¹) u T := by
  apply transportIntrinsicDisk H d
  intro Z _ same
  obtain ⟨T,t,_⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L H Z hs (same.trans hs)
  exact ⟨T,t⟩
#print axioms transportCrystalDisk
end Q484.CrystalFull
