import Q484.CrystalFull.TransportCrystalDisk
import Q484.CrystalFull.TransportLineTangentDisk
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal
variable {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]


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

theorem transportCrystalTangentDisk
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H : WeierstrassCurve Ball) [H.IsElliptic] (d : Fin 5 → Ball)
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let J := jetModelFive (emb ∘ jetModelCoeffs H) (emb ∘ d)
    TransportLineTangentData (J.c₄ * Polynomial.C (12 : K)⁻¹)
      (J.c₆ * Polynomial.C (216 : K)⁻¹) := by
  intro J
  exact transportLineTangentDisk _ _
    (transportCrystalDisk hq hpow hx hu hball f hf inj hℓ hπ L H d hs)
#print axioms transportCrystalTangentDisk
end Q484.CrystalFull
