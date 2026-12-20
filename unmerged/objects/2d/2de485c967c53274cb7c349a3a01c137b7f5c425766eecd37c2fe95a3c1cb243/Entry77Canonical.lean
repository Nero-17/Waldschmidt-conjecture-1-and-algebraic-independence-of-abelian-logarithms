import Q484.CrystalFull.JetManyFramesIntrinsic
import Q484.CrystalFull.TransportUnramifiedPick

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull IsLocalRing MvPowerSeries
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true

theorem entry77CanonicalUnique {H H' : WeierstrassCurve (traceTransportBall K)}
    (same : H.map (residue _) = H'.map (residue _)) (p : K) (hp : p ≠ 0) (hs : ‖p‖ < 1)
    (B : Matrix (Fin 2) (Fin 2) K) (det : B.det = 1) (line : TransportLineIntrinsic H H' B⁻¹) :
    ∃! B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹ := by
  refine ⟨B,⟨det,line⟩,fun C hC => ?_⟩
  have e := hC.2.unique line same p hp hs
  calc
    C = C * (B⁻¹ * B) := by rw [Matrix.nonsing_inv_mul B (by rw [det]; exact isUnit_one),mul_one]
    _ = B := by rw [← e,← mul_assoc,Matrix.mul_nonsing_inv C (by rw [hC.1]; exact isUnit_one),one_mul]

variable {p r : ℕ} [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p:(traceTransportBall K))}) (traceTransportBall K)]

theorem entry77CanonicalLift {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R)]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R)) (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (hv : ¬ IsUnit (p:(traceTransportBall K)))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (L : WeierstrassCurve R) [L.IsElliptic] (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _))
    (red : H.map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf))) :
    ∃! B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ TransportLineIntrinsic H H' B⁻¹ := by
  obtain ⟨s,_,hs⟩ := transport_actual_fiber f hf L H red
  obtain ⟨t,_,ht⟩ := transport_actual_fiber f hf L H' (same.symm.trans red)
  obtain ⟨_,_,_,P,W,init,_,pw,_,ode,_,_,ev⟩ :=
    transport_open_disk (jetModelUniversal L) hq hc hx hu hv f hf inj hp hπ
  have line := jetManyFrames_intrinsic hq hc hx hu hv f hf inj hp hπ L H H' s t hs ht P W pw init ode
  let G := traceGauge (transportShortEntry H') * P.map (traceTransportValue t.val) *
    W.map (traceTransportValue s.val) * traceGauge (-transportShortEntry H)
  have dw := congrArg Matrix.det (ev s.val s.property).2.1
  rw [Matrix.det_mul,(ev s.val s.property).1,one_mul,Matrix.det_one] at dw
  have dg : G.det = 1 := by
    simp only [G,Matrix.det_mul,trace_gauge_det,(ev t.val t.property).1,dw,one_mul]
  have hsmall : ‖(p:K)‖ < 1 := by rw [hπ]; exact (div_lt_one (by linarith : 0 < (p:ℝ))).mpr hp
  refine entry77CanonicalUnique same (p:K) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    hsmall G⁻¹ (by rw [Matrix.det_nonsing_inv,dg,Ring.inverse_one]) ?_
  have e : G⁻¹⁻¹ = G := by
    calc
      _ = G⁻¹⁻¹ * (G⁻¹ * G) := by rw [Matrix.nonsing_inv_mul G (by rw [dg]; exact isUnit_one),mul_one]
      _ = G := by rw [← mul_assoc,Matrix.nonsing_inv_mul _ (by rw [Matrix.det_nonsing_inv,dg,Ring.inverse_one]; exact isUnit_one),one_mul]
  rw [e]
  exact line

#print axioms entry77CanonicalLift
end Q484.Katz
