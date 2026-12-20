import Q484.CrystalFull.TransportLiftComparisonMarked
import Q484.CrystalFull.TransportShiftTarget
import Q484.CrystalFull.TransportLineIntrinsic
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

private theorem recover_marked_action {F : Type} [Field F]
    (u : Fˣ) (P Q : Matrix (Fin 2) (Fin 2) F)
    (eq : P * !![(u:F),0;0,(↑u⁻¹:F)] = !![(u:F),0;0,(↑u⁻¹:F)] * Q) :
    P = !![(u:F),0;0,(↑u⁻¹:F)] * Q * !![(↑u⁻¹:F),0;0,(u:F)] := by
  have h : (!![(u:F),0;0,(↑u⁻¹:F)] : Matrix (Fin 2) (Fin 2) F) *
      !![(↑u⁻¹:F),0;0,(u:F)] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  rw [← eq,Matrix.mul_assoc,h,Matrix.mul_one]

theorem transport_lift_line_marked_core
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    (transport_line_target : ∀ (O : ValuationSubring F) (ι : F →+* K)
      (α : O →+* traceTransportBall K) (H H' : WeierstrassCurve O)
      (c : O) (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      TransportShiftTarget (p:=p) O ι α H H' c P₀ P₀' →
      ∀ (Y : WeierstrassCurve (traceTransportBall K)) [Y.IsElliptic],
      Y.map (residue _) = (H.map α).map (residue _) →
      ∃ C C' : Matrix (Fin 2) (Fin 2) K,
        TransportLineIntrinsic Y (H.map α) C ∧ TransportLineIntrinsic Y (H'.map α) C' ∧
        C.det = 1 ∧ C'.det = 1 ∧ C⁻¹ * P₀.map ι * C = C'⁻¹ * P₀'.map ι * C')
    (H : WeierstrassCurve O) [H.IsElliptic] (v : VariableChange O)
    (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX (v.map (residue O)) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (v.map (residue O)) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true))
    (H' : WeierstrassCurve O) [H'.IsElliptic] (v' : VariableChange O)
    (D' : WeierstrassCurve (ResidueField O)) [D'.IsElliptic]
    (hd' : H'.map (residue O) = D') (hv' : v'.map (residue O) • D' = Y)
    (f' : D'.toAffine.Point ≃+ Y.toAffine.Point)
    (hf' : ∀ x : D'.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f' x) false = traceChangeX (v'.map (residue O)) (affineCoords D'.toAffine x false) ∧
      affineCoords Y.toAffine (f' x) true = traceChangeY (v'.map (residue O)) (affineCoords D'.toAffine x false)
        (affineCoords D'.toAffine x true)) :
    let E := H.map (algebraMap O F)
    let E' := H'.map (algebraMap O F)
    ∀ (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F),
    represents E T a → ∀ Q, LiftShortAction E a Q →
    ∀ (red : E.toAffine.Point →+ D.toAffine.Point), Function.Surjective red →
    TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red →
    (∀ n : ℕ, ∀ x, f (red ((a ^ n) x)) = (ψ ^ n) (f (red x))) →
    ∀ (a' : AddMonoid.End E'.toAffine.Point) (T' : Bool × Bool → MvPolynomial Bool F),
    represents E' T' a' → ∀ Q', LiftShortAction E' a' Q' →
    ∀ (red' : E'.toAffine.Point →+ D'.toAffine.Point), Function.Surjective red' →
    TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E' D' red' →
    (∀ n : ℕ, ∀ x, f' (red' ((a' ^ n) x)) = (ψ ^ n) (f' (red' x))) →
    let w := v.map (algebraMap O F)
    let w' := v'.map (algebraMap O F)
    ∀ Y₃ : WeierstrassCurve (traceTransportBall K), [Y₃.IsElliptic] →
      Y₃.map (residue _) = ((v • H).map α).map (residue _) →
      ∃ C C' : Matrix (Fin 2) (Fin 2) K,
        TransportLineIntrinsic Y₃ ((v • H).map α) C ∧
        TransportLineIntrinsic Y₃ ((v' • H').map α) C' ∧
        C.det = 1 ∧ C'.det = 1 ∧
        C⁻¹ * (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q * !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι * C =
        C'⁻¹ * (!![(w'.u:F),0;0,(↑w'.u⁻¹:F)] * Q' * !![(↑w'.u⁻¹:F),0;0,(w'.u:F)]).map ι * C' := by
  intro E E' a T ga Q hQ red sur spec powers a' T' ga' Q' hQ' red' sur' spec' powers' w w' Y₃ _ hy
  obtain ⟨P,P',hm,hm',c,h⟩ := transport_lift_comparison_marked hπ O ι α hvα Y ψ rat ne
    H v D hd hv f hf H' v' D' hd' hv' f' hf' a T ga Q hQ red sur spec powers
    a' T' ga' Q' hQ' red' sur' spec' powers'
  have comp := transport_shift_comparison (p:=p) O ι α (v • H) (v' • H') c
    (transportVertical (residue O c) • Y) P P'
    ((transportVertical c • (v • H)).map (algebraMap O F))
    ((transportVertical c • (v' • H')).map (algebraMap O F)) {c} ∅ (h ∅)
  have target := transport_shift_target O ι α (v • H) (v' • H') c P P' comp
  obtain ⟨C,C',hc,hc',det,det',eq⟩ := transport_line_target O ι α
    (v • H) (v' • H') c P P' target Y₃ hy
  refine ⟨C,C',hc,hc',det,det',?_⟩
  rw [← recover_marked_action w.u P Q hm,← recover_marked_action w'.u P' Q' hm']
  exact eq
#print axioms transport_lift_line_marked_core
end Q484.Crystal

