import Q484.CrystalFull.TransportLiftLineMarked
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_line_canonical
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
    ∀ Y₃ : WeierstrassCurve (traceTransportBall K), [Y₃.IsElliptic] →
      Y₃.map (residue _) = ((v • H).map α).map (residue _) →
      Y₃.map (residue _) = ((v' • H').map α).map (residue _) →
      ∀ C C' : Matrix (Fin 2) (Fin 2) K,
        TransportLineIntrinsic Y₃ ((v • H).map α) C →
        TransportLineIntrinsic Y₃ ((v' • H').map α) C' →
        C.det = 1 ∧ C'.det = 1 ∧
        C⁻¹ * (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q * !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι * C =
        C'⁻¹ * (!![(w'.u:F),0;0,(↑w'.u⁻¹:F)] * Q' * !![(↑w'.u⁻¹:F),0;0,(w'.u:F)]).map ι * C' := by
  intro E E' a T ga Q hQ red sur spec powers a' T' ga' Q' hQ' red' sur' spec' powers' w w' Y₃ _ hy hy' C C' hc hc'
  obtain ⟨U,U',hu,hu',det,det',eq⟩ := transport_lift_line_marked hπ O ι α hvα Y ψ rat ne
    H v D hd hv f hf H' v' D' hd' hv' f' hf' a T ga Q hQ red sur spec powers
    a' T' ga' Q' hQ' red' sur' spec' powers' Y₃ hy
  have hne : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp : ‖(p:K)‖ < 1 := by
    rw [hπ]
    have h : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) h
  rw [hc.unique hu hy (p:K) hne hp,hc'.unique hu' hy' (p:K) hne hp]
  exact ⟨det,det',eq⟩
#print axioms transport_line_canonical
end Q484.Crystal



