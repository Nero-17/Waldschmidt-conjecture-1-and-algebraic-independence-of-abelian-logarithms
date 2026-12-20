import Q484.JointCrystal.ManyPairHorizontalCompare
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
theorem manyPairHorizontalPath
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
    (close : ∀ j, ‖(traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j)‖ < 1)
    (e : PowerSeries (traceTransportBall K) →+* K)
    (es : ∀ b, HasSum (fun n : ℕ => (traceTransportBall K).subtype (PowerSeries.coeff n b) * (u:K)^n) (e b))
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (pw : P * W = 1)
    (init : P.map constantCoeff = 1)
    (eval : ∀ t : Fin 5 → K, (∀ j, ‖t j‖ < 1) →
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1) :
    let M := fun i : Fin 5 => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)
    (∀ k, P.map (pderiv k) = M k * P) →
    ∀ C, (H' = H ∧ C = 1) ∨ CrystalShortCompare ℓ r H H' ((jetModelUniversal L).map (traceIntegralConstant f hf)) C →
    let i := (traceTransportBall K).subtype
    let a := fun k => i (jetModelCoeffs H k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) (jetModelFive (jetModelCoeffs H) d).b₂
    traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (traceTransportValue a) *
      (W.map (traceTransportValue (a+(u:K)•v)) * traceGauge (e b₂/12)) = C := by
  intro M ode C hc i a v b₂
  obtain ⟨last,small',start,conv,finish⟩ := jetModelBallPath H H' u small d
    (fun j => sub_eq_iff_eq_add'.mpr (diff j)) f L close
  rw [jetLong_constant] at start
  obtain ⟨e',_,hs,ev⟩ := jetLong_values i (fun x => x.property) (u:K) small
  rw [jetAt_apply,ev b₂,(hs b₂).unique (es b₂)] at finish
  rw [start,neg_neg,finish,last]
  rcases hc with ⟨he,rfl⟩ | hc
  · rw [he]
    change traceGauge _ * P.map (traceTransportValue a) * (W.map (traceTransportValue a) * _) = _
    rw [mul_assoc,← mul_assoc (P.map _),(eval a close).1,one_mul,trace_gauge_mul_neg]
  exact manyPairHorizontalCompare hq hpow hx hu hball f hf inj hℓ hπ L H H' hs₀ ht₀ u d small diff
    ⟨a,close⟩ ⟨_,small'⟩ (fun _ => rfl) (fun _ => rfl) P W pw init ode
    (eval _ small').1 (eval _ close).2 C hc
#print axioms manyPairHorizontalPath
end Q484.CrystalFull
