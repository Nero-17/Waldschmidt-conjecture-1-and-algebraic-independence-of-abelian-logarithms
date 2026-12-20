import Q484.CrystalFull.TransportCrystalEndpoint
import Q484.CrystalFull.JetManyFramesOpen
import Q484.CrystalFull.JetModelHorizontalUnique
import Q484.CrystalFull.TransportLineFrame
import Q484.CrystalFull.TransportLineIntrinsic
namespace Q484.CrystalFull
open IsLocalRing
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000 in
theorem manyPairHorizontalCompare
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs₀ : H.map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)))
    (ht₀ : H'.map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)))
    (u : traceTransportBall K) (d : Fin 5 → traceTransportBall K) (small : ‖(u:K)‖ < 1)
    (diff : ∀ j, jetModelCoeffs H' j = jetModelCoeffs H j + u*d j)
    (s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1})
    (hs : ∀ j, s.val j = (traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j))
    (ht : ∀ j, t.val j = (traceTransportBall K).subtype (jetModelCoeffs H' j) - f (jetModelCoeffs L j))
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (pw : P * W = 1)
    (init : P.map constantCoeff = 1) :
    let M := fun i : Fin 5 => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)
    (∀ k, P.map (pderiv k) = M k * P) →
    P.map (traceTransportValue t.val) * W.map (traceTransportValue t.val) = 1 →
    W.map (traceTransportValue s.val) * P.map (traceTransportValue s.val) = 1 →
    ∀ C, CrystalShortCompare ℓ r H H' ((jetModelUniversal L).map (traceIntegralConstant f hf)) C →
      traceGauge (transportShortEntry H) * P.map (traceTransportValue s.val) *
        (W.map (traceTransportValue t.val) * traceGauge (-transportShortEntry H')) = C := by
  intro M ode pt ws C hc
  have line := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H H' s t hs ht P W pw init ode
  have eq := transportCrystalEndpoint hq hpow hx hu hball f hf inj hℓ hπ L H H' hs₀ ht₀ u d small diff _
    (line u d small diff)
  rw [(eq.2 C).mp hc]
  symm
  apply Matrix.inv_eq_right_inv
  rw [mul_assoc _ (traceGauge (-transportShortEntry H)), ← mul_assoc (traceGauge (-transportShortEntry H)),
    ← mul_assoc (traceGauge (-transportShortEntry H)), trace_gauge_neg_mul, one_mul,
    mul_assoc _ (W.map (traceTransportValue s.val)), ← mul_assoc (W.map (traceTransportValue s.val)),
    ws, one_mul, mul_assoc, ← mul_assoc (P.map (traceTransportValue t.val)), pt, one_mul, trace_gauge_mul_neg]
#print axioms manyPairHorizontalCompare
end Q484.CrystalFull
