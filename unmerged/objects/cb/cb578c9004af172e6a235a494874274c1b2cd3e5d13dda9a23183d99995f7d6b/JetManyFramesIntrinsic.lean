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
theorem jetManyFrames_intrinsic
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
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
    TransportLineIntrinsic H H'
      (traceGauge (transportShortEntry H') * P.map (traceTransportValue t.val) *
        W.map (traceTransportValue s.val) * traceGauge (-transportShortEntry H)) := by
  intro M ode u d hu' diff
  obtain ⟨_,_,_,P₀,W₀,init₀,_,_,wp,ode₀,_,coef,_⟩ :=
    transport_open_disk (jetModelUniversal L) hq hpow hx hu hball f hf inj hℓ hπ
  have he := jetModelHorizontalUnique M P P₀ (init.trans init₀.symm) ode ode₀
  subst P₀
  have hw : W₀ = W := by
    calc
      W₀ = W₀ * (P * W) := by rw [pw, Matrix.mul_one]
      _ = W := by rw [← Matrix.mul_assoc,wp,Matrix.one_mul]
  subst W₀
  exact transport_line_frame (Nat.le_of_lt hq) hu f L H H' u hu' d
    (fun j => sub_eq_iff_eq_add'.mpr (diff j)) s t hs ht P W pw coef ode
#print axioms jetManyFrames_intrinsic
end Q484.CrystalFull
