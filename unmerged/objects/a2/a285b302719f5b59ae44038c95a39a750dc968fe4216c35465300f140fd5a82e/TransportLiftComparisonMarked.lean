import Q484.CrystalFull.TransportOriginalMarked
import Q484.CrystalFull.TransportLiftComparisonActual
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_lift_comparison_marked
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
    ∃ (P₀ P₀' : Matrix (Fin 2) (Fin 2) F),
      P₀ * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q ∧
      P₀' * !![(w'.u:F),0;0,(↑w'.u⁻¹:F)] = !![(w'.u:F),0;0,(↑w'.u⁻¹:F)] * Q' ∧
      ∃ c : O,
      let L := transportVertical c • (v • H)
      let L' := transportVertical c • (v' • H')
      let D₂ := transportVertical (residue O c) • Y
      ∀ extra₂, TransportShiftConclusion (p:=p) O ι α L L' D₂ P₀ P₀'
        (L.map (algebraMap O F)) (L'.map (algebraMap O F)) {c} extra₂ := by
  intro E E' a T ga Q hQ red sur spec powers a' T' ga' Q' hQ' red' sur' spec' powers' w w'
  obtain ⟨eq,b,U,P,ρ,hU,hP,hm,sr,sp,comm,_⟩ :=
    transport_original_marked O H v D Y hd hv f hf ψ a T ga Q hQ red sur spec powers
  obtain ⟨eq',b',U',P',ρ',hU',hP',hm',sr',sp',comm',_⟩ :=
    transport_original_marked O H' v' D' Y hd' hv' f' hf' ψ a' T' ga' Q' hQ' red' sur' spec' powers'
  refine ⟨P,P',hm,hm',?_⟩
  exact transport_lift_comparison_actual hπ O ι α hvα (v • H) (v' • H') Y eq eq'
    ((v • H).map (algebraMap O F)) ((v' • H').map (algebraMap O F)) rfl rfl
    b b' U U' hU hU' P P' hP hP' ψ rat ne ρ sr sp comm ρ' sr' sp' comm'
#print axioms transport_lift_comparison_marked
end Q484.Crystal

