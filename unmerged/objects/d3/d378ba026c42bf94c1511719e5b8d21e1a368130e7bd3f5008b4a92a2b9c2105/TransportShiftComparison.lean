import Q484.CrystalFull.TransportShiftConclude
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
def TransportShiftComparison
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
      C⁻¹ * P₀.map ι * C = P₀'.map ι

private theorem transport_shift_inverse {L C M N : Matrix (Fin 2) (Fin 2) K}
    (lc : L*C = 1) (cl : C*L = 1) (cd : C.det = 1) (eq : C⁻¹*M*C = N) :
    L = C⁻¹ ∧ L.det = 1 ∧ M*C = C*N ∧ N*L = L*M ∧ C⁻¹*M*C = N := by
  have inv : L = C⁻¹ := (Matrix.inv_eq_left_inv lc).symm
  have det := congrArg Matrix.det lc
  rw [Matrix.det_mul,cd,mul_one,Matrix.det_one] at det
  refine ⟨inv,det,?_,?_,eq⟩
  · rw [← eq,← inv,← Matrix.mul_assoc,← Matrix.mul_assoc,cl,Matrix.one_mul]
  · rw [← eq,← inv,Matrix.mul_assoc,cl,Matrix.mul_one]

theorem transport_shift_comparison
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    (ι : F →+* K) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (H H' : WeierstrassCurve O) [H.IsElliptic] [H'.IsElliptic] (c : O)
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (Z₀ Z₀' : WeierstrassCurve F) [Z₀.IsElliptic] [Z₀'.IsElliptic]
    (extra : Finset O) (extra₂ : Finset (ResidueField O))
    (h : TransportShiftConclusion (p:=p) O ι α (transportVertical c • H) (transportVertical c • H')
      D₂ P₀ P₀' Z₀ Z₀' extra extra₂) :
    TransportShiftComparison (p:=p) O ι α H H' c P₀ P₀' := by
  letI := transport_ball_algebra p K
  unfold TransportShiftComparison
  unfold TransportShiftConclusion at h
  refine h.elim fun k₀ h0 => ?_
  refine h0.elim fun fin h1 => ?_
  refine h1.elim fun sur h2 => ?_
  refine h2.elim fun ext₂ h3 => ?_
  refine h3.elim fun coeffs h4 => ?_
  refine h4.elim fun ext₁ h5 => ?_
  refine h5.elim fun X h6 => ?_
  refine h6.elim fun X' h7 => ?_
  refine h7.elim fun good h8 => ?_
  refine h8.elim fun good' h9 => ?_
  refine h9.elim fun eqX h10 => ?_
  refine h10.elim fun eqX' h11 => ?_
  refine h11.elim fun hX h12 => ?_
  refine h12.elim fun hX' h13 => ?_
  refine h13.elim fun eqρ h14 => ?_
  refine h14.elim fun R h15 => ⟨R,?_⟩
  refine h15.elim fun finit h16 => ⟨finit,?_⟩
  refine h16.elim fun free h17 => ⟨free,?_⟩
  refine h17.elim fun compR h18 => ⟨compR,?_⟩
  refine h18.elim fun γ h19 => ?_
  refine h19.elim fun surγ h20 => ?_
  refine h20.elim fun kerγ h21 => ?_
  refine h21.elim fun red h22 => ?_
  refine h22.elim fun J₀ h23 => ⟨J₀,?_⟩
  refine h23.elim fun goodJ h24 => ⟨goodJ,?_⟩
  refine h24.elim fun hj h25 => ?_
  refine h25.elim fun r h26 => ⟨r,?_⟩
  refine h26.elim fun card h27 => ?_
  refine h27.elim fun hq h28 => ⟨hq,?_⟩
  refine h28.elim fun hc h29 => ⟨hc,?_⟩
  refine h29.elim fun hx h30 => ⟨hx,?_⟩
  refine h30.elim fun compM h31 => ⟨compM,?_⟩
  refine h31.elim fun hu h32 => ⟨hu,?_⟩
  refine h32.elim fun hv h33 => ⟨hv,?_⟩
  refine h33.elim fun hf h34 => ⟨hf,?_⟩
  refine h34.elim fun inj h35 => ⟨inj,?_⟩
  refine h35.elim fun align h36 => ?_
  refine h36.elim fun P h37 => ⟨P,?_⟩
  refine h37.elim fun B h38 => ⟨B,?_⟩
  refine h38.elim fun p0 h39 => ⟨p0,?_⟩
  refine h39.elim fun b0 h40 => ⟨b0,?_⟩
  refine h40.elim fun pb h41 => ⟨pb,?_⟩
  refine h41.elim fun bp h42 => ⟨bp,?_⟩
  refine h42.elim fun dp h43 => ⟨dp,?_⟩
  refine h43.elim fun db h44 => ⟨db,?_⟩
  refine h44.elim fun bnd h45 => ⟨bnd,?_⟩
  refine h45.elim fun k h46 => ⟨k,?_⟩
  refine h46.elim fun U h47 => ⟨U,?_⟩
  refine h47.elim fun inv h48 => ⟨inv,?_⟩
  refine h48.elim fun inv' h49 => ⟨inv',?_⟩
  refine h49.elim fun s h50 => ⟨s,?_⟩
  refine h50.elim fun t h51 => ⟨t,?_⟩
  refine h51.elim fun has h52 => ⟨has,?_⟩
  refine h52.elim fun has' h53 => ⟨has',?_⟩
  refine h53.elim fun hasX h54 => ?_
  refine h54.elim fun hasX' h55 => ?_
  refine h55.elim fun coord h56 => ⟨coord,?_⟩
  refine h56.elim fun coord' h57 => ⟨coord',?_⟩
  refine h57.elim fun lc h58 => ⟨lc,?_⟩
  refine h58.elim fun cl h59 => ⟨cl,?_⟩
  refine h59.elim fun ci h60 => ⟨ci,?_⟩
  refine h60.elim fun cd h61 => ⟨cd,?_⟩
  exact transport_shift_inverse lc cl cd h61
#print axioms transport_shift_comparison
end Q484.Crystal
