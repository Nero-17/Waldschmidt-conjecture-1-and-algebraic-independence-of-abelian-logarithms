import Q484.CrystalFull.TransportLineNormalizedFlow
import Q484.CrystalFull.TransportLineEndpoint
import Q484.CrystalFull.JetModelBallPath
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2500000
theorem transport_line_frame {K R : Type} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [CommRing R]
    {p q : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R)]
    (hq : 1 ≤ q) (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R))
    (f : R →+* K) (L : WeierstrassCurve R) [L.IsElliptic]

    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (u : traceTransportBall K) (hu' : ‖(u:K)‖ < 1)
    (d : Fin 5 → traceTransportBall K) (diff : ∀ j, jetModelCoeffs H' j - jetModelCoeffs H j = u * d j)
    (s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1})
    (hs : ∀ j, s.val j = (traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j))
    (ht : ∀ j, t.val j = (traceTransportBall K).subtype (jetModelCoeffs H' j) - f (jetModelCoeffs L j))
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (pw : P * W = 1)
    (bnd : ∀ i j n, ‖coeff n (P i j)‖ ≤ max 1 ((q:ℝ) * n.degree) ∧
      ‖coeff n (W i j)‖ ≤ max 1 ((q:ℝ) * n.degree)) :
    let M := fun k : Fin 5 => (traceCompleteConnection (jetModelUniversal L) hu
      ((pderiv k : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    let i := (traceTransportBall K).subtype
    let J := jetModelFive (i ∘ jetModelCoeffs H) (i ∘ d)
    (∀ k, P.map (pderiv k) = M k * P) →
    TransportLineEndpoint (J.c₄ * Polynomial.C (12:K)⁻¹) (J.c₆ * Polynomial.C (216:K)⁻¹) (u:K)
      (traceGauge (transportShortEntry H') * P.map (traceTransportValue t.val) *
        W.map (traceTransportValue s.val) * traceGauge (-transportShortEntry H)) := by
  intro M i J ode
  have close (j) : ‖(traceTransportBall K).subtype (jetModelCoeffs H j) - f (jetModelCoeffs L j)‖ < 1 := by
    rw [← hs]; exact s.property j
  letI : ((jetModelFive (jetModelCoeffs H) d).map (Polynomial.evalRingHom 0)).IsElliptic := by
    rw [jetModelFive_center]
    exact inferInstanceAs H.IsElliptic
  obtain ⟨h,r,hr,hr',ha,hv,flow⟩ := transport_line_normalized_flow hq hu f L i (fun z => z.property)
    (jetModelCoeffs H) d close P (fun a b n => (bnd a b n).1) ode
  obtain ⟨last,_,init,hc,ev⟩ := jetModelBallPath H H' u hu' d diff f L close
  have inv := (transport_shift_values q P W bnd s).1 pw
  have hh : s.val = fun j => i (jetModelCoeffs H j) - f (jetModelCoeffs L j) := funext hs
  rw [hh] at inv
  obtain ⟨conv,e,zero,sys⟩ := jetShiftShort_side P W _ _ (q:=(q:ℝ)) (by exact_mod_cast hq)
    hr hr' ha hv (fun a b n => (bnd a b n).1) inv (u:K) hu' _ hc _ _ _ flow
  refine ⟨h,_,conv,?_,zero,sys⟩
  rw [e,ev,neg_neg,init,last,hh,show t.val = _ from funext ht]
  simp only [Matrix.mul_assoc,i]
#print axioms transport_line_frame
end Q484.CrystalFull
