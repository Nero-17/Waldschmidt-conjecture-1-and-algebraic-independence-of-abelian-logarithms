import Q484.CrystalFull.JetManyFramesOpen
import Q484.CrystalFull.TransportShiftTriangle
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2500000
theorem transport_line_normalized_flow {K R : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [CommRing R]
    {p q : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R)]
    (hq : 1 ≤ q) (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R))
    (f : R →+* K) (L : WeierstrassCurve R) [L.IsElliptic]
    (i : traceTransportBall K →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (c d : Fin 5 → traceTransportBall K) [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (close : ∀ k, ‖i (c k) - f (jetModelCoeffs L k)‖ < 1)
    (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (bnd : ∀ i j n, ‖coeff n (P i j)‖ ≤ max 1 ((q:ℝ) * n.degree)) :
    let M := fun k : Fin 5 => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv k : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    let J := jetModelFive c d
    let A := (jetModelFive (i ∘ c) (i ∘ d)).c₄ * Polynomial.C (12:K)⁻¹
    let B := (jetModelFive (i ∘ c) (i ∘ d)).c₆ * Polynomial.C (216:K)⁻¹
    let a := fun k => i (c k) - f (jetModelCoeffs L k)
    let v := fun k => i (d k)
    let b₂ := Polynomial.aeval (PowerSeries.X : PowerSeries (traceTransportBall K)) J.b₂
    (∀ k, P.map (pderiv k) = M k * P) →
    ∃ h : (A^3-27*B^2).eval 0 ≠ 0, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ (∀ k, ‖a k‖ ≤ s) ∧
      (∀ k, ‖v k‖ ≤ 1) ∧
      let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
      (jetShiftMatrix P a v).map PowerSeries.derivative =
        jetShiftLongConnection (jetLongSeries i b₂) r.α r.β r.k * jetShiftMatrix P a v := by
  intro M J A B a v b₂ ode
  obtain ⟨h,_,_,_,s,hs,hs',ha,hv,hc,hU,hV⟩ :=
    jetModelFive_path (RingHom.id K) i hi f L c d (i ∘ c) (i ∘ d) rfl rfl close
  refine ⟨h,s,hs,hs',ha,hv,?_⟩
  let W := jetModelPolynomial L f
  have sys := transportShift_system (jetModelUniversal L) hu f W (jetModelUniversal_map L f)
  rw [← hc]
  apply jetShiftStandard_ode (σ:=Unit) (RingHom.id K) A B h P a v (q:=(q:ℝ))
    (by exact_mod_cast hq) hs hs' ha hv bnd _ _ _ _ hU hV
  intro k
  rw [ode,← smul_mul_assoc,sys]
#print axioms transport_line_normalized_flow
end Q484.CrystalFull
