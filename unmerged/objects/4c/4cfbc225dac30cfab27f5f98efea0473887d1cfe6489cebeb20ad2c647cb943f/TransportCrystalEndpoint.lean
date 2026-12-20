import Q484.CrystalFull.TransportCrystalCompare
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


theorem transportCrystalEndpoint
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (ht : H'.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (u : Ball) (d : Fin 5 → Ball) (hsmall : ‖(u:K)‖ < 1)
    (diff : ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j) :
    let J := jetModelFive (emb ∘ jetModelCoeffs H) (emb ∘ d)
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    ∀ T, TransportLineEndpoint (J.c₄ * Polynomial.C (12 : K)⁻¹) (J.c₆ * Polynomial.C (216 : K)⁻¹) (u:K) T →
      (T⁻¹).det = 1 ∧ ∀ C, CrystalShortCompare ℓ r H H' W C ↔ C = T⁻¹ := by
  intro J W T hT
  obtain ⟨S,line,det,compare⟩ := transportCrystalCompare hq hpow hx hu hball f hf inj hℓ hπ L H H' hs ht
  have he : T = S := hT.unique (line u d hsmall diff)
  rw [he]
  exact ⟨det,compare⟩
#print axioms transportCrystalEndpoint
end Q484.CrystalFull
