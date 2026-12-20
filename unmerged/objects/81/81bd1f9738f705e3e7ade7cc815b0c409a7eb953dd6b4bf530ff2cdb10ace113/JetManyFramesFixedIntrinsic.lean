import Q484.CrystalFull.JetManyFramesIntrinsic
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
theorem jetManyFrames_fixed_intrinsic
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1) (c d : Fin 5 → R)
    (z : K) (hz : ‖z‖ < 1) (e : PowerSeries R →+* K) (ex : e PowerSeries.X = z)
    (es : ∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * z^n) (e s))
    (start : ∀ j, (traceTransportBall K).subtype (jetModelCoeffs H j) = i (c j))
    (last : ∀ j, (traceTransportBall K).subtype (jetModelCoeffs H' j) = i (c j) + z*i (d j))
    (close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1)
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (pw : P * W = 1) (init : P.map constantCoeff = 1) :
    let M := fun i : Fin 5 => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv i : Derivation R₀ (MvPowerSeries (Fin 5) R₀) (MvPowerSeries (Fin 5) R₀)).restrictScalars ℤ_[ℓ])).map
        (MvPowerSeries.map f)
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries R) (jetModelFive c d).b₂
    (∀ k, P.map (pderiv k) = M k * P) →
    (∀ (t : Fin 5 → K), (∀ k, ‖t k‖ < 1) →
      P.map (traceTransportValue t) * W.map (traceTransportValue t) = 1 ∧
      W.map (traceTransportValue t) * P.map (traceTransportValue t) = 1) →
    TransportLineIntrinsic H H'
      (traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) * P.map (traceTransportValue a) *
        (W.map (traceTransportValue (a+z•v)) * traceGauge (e b₂/12)))⁻¹ := by
  intro M a v b₂ ode ev
  have ht (j) : ‖(a + z • v) j‖ < 1 := by
    change ‖a j + z * i (d j)‖ < 1
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul]
    exact max_lt (close j) ((mul_le_of_le_one_right (norm_nonneg _) (hi _)).trans_lt hz)
  have line := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H H'
    ⟨a,close⟩ ⟨a+z•v,ht⟩ (fun j => by rw [start])
    (fun j => by rw [last]; change i (c j) - _ + z*i (d j) = _; abel) P W pw init ode
  have read (E : WeierstrassCurve (traceTransportBall K)) (w : K)
      (h : ∀ j, (traceTransportBall K).subtype (jetModelCoeffs E j) = i (c j) + w*i (d j)) :
      -(((jetModelFive c d).b₂.map i).eval w / 12) = transportShortEntry E := by
    have ha : (E.a₁:K) = i (c 0) + w*i (d 0) := h 0
    have hb : (E.a₂:K) = i (c 1) + w*i (d 1) := h 1
    simp [WeierstrassCurve.b₂,jetModelFive,transportShortEntry,ha,hb,neg_div]
    ring
  have es₀ := DFunLike.congr_fun (jetModelSeriesEval_center i) (jetModelFive c d).b₂
  change i (PowerSeries.constantCoeff b₂) = ((jetModelFive c d).b₂.map i).eval 0 at es₀
  have es₁ := DFunLike.congr_fun (jetModelSeriesEval i z e ex es) (jetModelFive c d).b₂
  change e b₂ = ((jetModelFive c d).b₂.map i).eval z at es₁
  have first := read H 0 (fun j => by simpa using start j)
  have final := read H' z last
  rw [es₀,first,es₁,show ((jetModelFive c d).b₂.map i).eval z / 12 =
      -transportShortEntry H' by rw [← final,neg_neg]]
  convert line using 1
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (traceGauge (-transportShortEntry H')),trace_gauge_neg_mul,one_mul,
    ← Matrix.mul_assoc (W.map (traceTransportValue (a+z•v))),(ev _ ht).2,one_mul,
    ← Matrix.mul_assoc (P.map (traceTransportValue a)),(ev _ close).1,one_mul,trace_gauge_mul_neg]
#print axioms jetManyFrames_fixed_intrinsic
end Q484.CrystalFull


