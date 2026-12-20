import Q484.CrystalFull.JetManyFramesIntrinsic
import Q484.CrystalFull.JetManyFramesOpen
import Q484.CrystalFull.JetModelHorizontalUnique
import Q484.CrystalFull.TransportLineFrame
import Q484.CrystalFull.TransportLineIntrinsic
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
set_option maxHeartbeats 5500000 in
theorem jetManyFrames_triangle
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' U : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (s t w : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1})
    (hs : ∀ j, s.val j = (traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j))
    (ht : ∀ j, t.val j = (traceTransportBall K).subtype (jetModelCoeffs H' j) - f (jetModelCoeffs L j))
    (hw : ∀ j, w.val j = (traceTransportBall K).subtype (jetModelCoeffs U j) - f (jetModelCoeffs L j))
    :
    ∃ C D T : Matrix (Fin 2) (Fin 2) K,
      TransportLineIntrinsic H U C ∧ TransportLineIntrinsic H' U D ∧
      TransportLineIntrinsic H H' T ∧ D * T = C := by
  obtain ⟨_,_,_,P,W,init,_,pw,_,ode,_,_,ev⟩ :=
    transport_open_disk (jetModelUniversal L) hq hpow hx hu hball f hf inj hℓ hπ
  have inv := (ev t.val t.property).2.2.1
  have c := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H U s w hs hw P W pw init ode
  have d := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H' U t w ht hw P W pw init ode
  have a := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H H' s t hs ht P W pw init ode
  refine ⟨_,_,_,c,d,a,?_⟩
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (traceGauge (-transportShortEntry H')),trace_gauge_neg_mul,one_mul,
    ← Matrix.mul_assoc (W.map (traceTransportValue t.val)),inv,one_mul]
#print axioms jetManyFrames_triangle
end Q484.CrystalFull

