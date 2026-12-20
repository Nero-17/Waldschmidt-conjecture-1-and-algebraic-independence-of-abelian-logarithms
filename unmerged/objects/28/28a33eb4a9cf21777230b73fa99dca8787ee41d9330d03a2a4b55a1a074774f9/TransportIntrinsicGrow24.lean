import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.TransportShortPairGrowN6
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


theorem transportIntrinsicGrow24
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (ht : H'.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) 
    {T : Matrix (Fin 2) (Fin 2) K} (hT : TransportLineIntrinsic H H' T) :
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    (T⁻¹).det = 1 ∧ ShortGrowEventN6 hball emb H H' W
      (transportShortEntry H) (transportShortEntry H') T r := by
  obtain ⟨S,hS,det,grow⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L H H' hs ht
  have small : ‖(ℓ:K)‖ < 1 := by
    rw [hπ]
    simpa only [div_one] using one_div_lt_one_div_of_lt zero_lt_one hℓ
  have eq := hT.unique hS (hs.trans ht.symm) (ℓ:K)
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) small
  subst T
  exact ⟨det,grow⟩
#print axioms transportIntrinsicGrow24
end Q484.CrystalFull
