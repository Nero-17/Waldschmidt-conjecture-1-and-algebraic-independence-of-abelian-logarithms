import Q484.CrystalFull.TransportShiftComparison
import Q484.CrystalFull.TransportShiftFrameDet
import Q484.CrystalFull.TransportShiftThirdCoord
import Q484.Crystal.TraceTransportPowerSystem
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
def TransportShiftTarget
    {F : Type} [Field F] (O : ValuationSubring F)
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (H H' : WeierstrassCurve O) (c : O) (P₀ P₀' : Matrix (Fin 2) (Fin 2) F) : Prop :=
    letI := transport_ball_algebra p K
    let T := transportVertical c • H
    let T' := transportVertical c • H'
          ∃ R : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] R ∧
          Module.Free ℤ_[p] R ∧
          ∃ compR : IsAdicComplete (Ideal.span {(p:R)}) R,
          letI := compR
          ∃ (J₀ : WeierstrassCurve R) (goodJ : J₀.IsElliptic),
          letI := goodJ
          ∃ r : ℕ, 1 < p^r ∧
          (∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) ∧ ¬ IsUnit (p:R) ∧
          ∃ compM : IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R),
          letI := compM
          ∃ (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (hv : ¬ IsUnit (p:traceTransportBall K)),
          let f := (traceTransportBall K).subtype.comp R.val.toRingHom
          ∃ hf : ∀ x, ‖f x‖ ≤ 1, Function.Injective f ∧
    let A := jetModelUniversal J₀
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : (Fin 5) → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : (Fin 5) => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∃ s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
        T.map α = E s ∧ T'.map α = E t ∧
        (∀ k, s.val k = (traceTransportBall K).subtype (jetModelCoeffs (T.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
        (∀ k, t.val k = (traceTransportBall K).subtype (jetModelCoeffs (T'.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧
      L = C⁻¹ ∧ L.det = 1 ∧ P₀.map ι * C = C * P₀'.map ι ∧
      P₀'.map ι * L = L * P₀.map ι ∧
      C⁻¹ * P₀.map ι * C = P₀'.map ι ∧
      ∀ Y : WeierstrassCurve (traceTransportBall K), Y.map (residue _) = (T.map α).map (residue _) →
      ∃ z : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1}, Y = E z ∧
      (∀ i, z.val i = (traceTransportBall K).subtype (jetModelCoeffs Y i) - f (jetModelCoeffs J₀ i)) ∧
      let G := transportShiftFrame P B (fun x => transportShortEntry (E x))
      (G s z).det = 1 ∧ (G t z).det = 1 ∧
      (G s z)⁻¹ = G z s ∧ (G t z)⁻¹ = G z t ∧
      C * G t z = G s z ∧ L * G s z = G t z ∧
      (G s z)⁻¹ * P₀.map ι * G s z = (G t z)⁻¹ * P₀'.map ι * G t z

theorem transport_shift_target
    {F : Type} [Field F] (O : ValuationSubring F) (ι : F →+* K)
    (α : O →+* traceTransportBall K) (H H' : WeierstrassCurve O)
    (c : O) (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (h : TransportShiftComparison (p:=p) O ι α H H' c P₀ P₀') :
    TransportShiftTarget (p:=p) O ι α H H' c P₀ P₀' := by
  letI := transport_ball_algebra p K
  unfold TransportShiftComparison at h
  unfold TransportShiftTarget
  refine h.elim fun R h0 => ⟨R,?_⟩
  refine h0.elim fun finit h1 => ⟨finit,?_⟩
  refine h1.elim fun free h2 => ⟨free,?_⟩
  refine h2.elim fun compR h3 => ⟨compR,?_⟩
  refine h3.elim fun J₀ h4 => ⟨J₀,?_⟩
  refine h4.elim fun goodJ h5 => ⟨goodJ,?_⟩
  refine h5.elim fun r h6 => ⟨r,?_⟩
  refine h6.elim fun hq h7 => ⟨hq,?_⟩
  refine h7.elim fun hc h8 => ⟨hc,?_⟩
  refine h8.elim fun hx h9 => ⟨hx,?_⟩
  refine h9.elim fun compM h10 => ⟨compM,?_⟩
  refine h10.elim fun hu h11 => ⟨hu,?_⟩
  refine h11.elim fun hv h12 => ⟨hv,?_⟩
  refine h12.elim fun hf h13 => ⟨hf,?_⟩
  refine h13.elim fun inj h14 => ⟨inj,?_⟩
  refine h14.elim fun P h15 => ⟨P,?_⟩
  refine h15.elim fun B h16 => ⟨B,?_⟩
  refine h16.elim fun p0 h17 => ⟨p0,?_⟩
  refine h17.elim fun b0 h18 => ⟨b0,?_⟩
  refine h18.elim fun pb h19 => ⟨pb,?_⟩
  refine h19.elim fun bp h20 => ⟨bp,?_⟩
  refine h20.elim fun dp h21 => ⟨dp,?_⟩
  refine h21.elim fun db h22 => ⟨db,?_⟩
  refine h22.elim fun bnd h23 => ⟨bnd,?_⟩
  refine h23.elim fun k h24 => ⟨k,?_⟩
  refine h24.elim fun U h25 => ⟨U,?_⟩
  refine h25.elim fun inv h26 => ⟨inv,?_⟩
  refine h26.elim fun inv' h27 => ⟨inv',?_⟩
  refine h27.elim fun s h28 => ⟨s,?_⟩
  refine h28.elim fun t h29 => ⟨t,?_⟩
  refine h29.elim fun has h30 => ⟨has,?_⟩
  refine h30.elim fun has' h31 => ⟨has',?_⟩
  refine h31.elim fun coord h32 => ⟨coord,?_⟩
  refine h32.elim fun coord' h33 => ⟨coord',?_⟩
  refine h33.elim fun lc h34 => ⟨lc,?_⟩
  refine h34.elim fun cl h35 => ⟨cl,?_⟩
  refine h35.elim fun ci h36 => ⟨ci,?_⟩
  refine h36.elim fun cd h37 => ⟨cd,?_⟩
  refine h37.elim fun li h38 => ⟨li,?_⟩
  refine h38.elim fun ld h39 => ⟨ld,?_⟩
  refine h39.elim fun inter h40 => ⟨inter,?_⟩
  refine h40.elim fun inter' h41 => ⟨inter',?_⟩
  refine ⟨h41,?_⟩
  intro Y hy
  let f := (traceTransportBall K).subtype.comp R.val.toRingHom
  obtain ⟨z,hz,hcoord⟩ := transport_shift_third_coord f hf J₀
    ((transportVertical c • H).map α) s coord Y hy
  refine ⟨z,hz,hcoord,?_⟩
  let E := fun x : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1} =>
    (jetModelUniversal J₀).map (traceIntegralEval f hf x.val x.property)
  let g := fun x => transportShortEntry (E x)
  have tr := (trace_transport_power_system (jetModelUniversal J₀) hu r hq f inj hc).1
  exact ⟨transport_shift_frame_det (p^r) _ P B tr p0 pb dp bnd g s z,
    transport_shift_frame_det (p^r) _ P B tr p0 pb dp bnd g t z,
    transport_shift_frame_inv (p^r) P B pb bp bnd g s z,
    transport_shift_frame_inv (p^r) P B pb bp bnd g t z,
    transport_shift_triangle (p^r) P B pb bp bnd g s t z,
    transport_shift_triangle (p^r) P B pb bp bnd g t s z,
    transport_shift_conjugate (p^r) P B pb bp bnd g s t z (P₀.map ι) (P₀'.map ι) inter⟩
#print axioms transport_shift_target
end Q484.Crystal
