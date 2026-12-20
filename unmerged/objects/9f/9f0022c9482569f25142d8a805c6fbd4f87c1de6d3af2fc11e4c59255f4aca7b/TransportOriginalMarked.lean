import Q484.CrystalFull.TransportMarkedResidue
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true
theorem transport_original_marked {F : Type*} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]
    (H : WeierstrassCurve O) [H.IsElliptic] (v : VariableChange O)
    (D Y : WeierstrassCurve (ResidueField O)) [D.IsElliptic] [Y.IsElliptic]
    (hd : H.map (residue O) = D) (hv : v.map (residue O) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX (v.map (residue O)) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (v.map (residue O)) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true))
    (ψ : AddMonoid.End Y.toAffine.Point) :
    let E := H.map (algebraMap O F)
    let H' := v • H
    let E' := H'.map (algebraMap O F)
    let w := v.map (algebraMap O F)
    ∀ (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool F),
    represents E T a → ∀ Q, LiftShortAction E a Q →
    ∀ (red : E.toAffine.Point →+ D.toAffine.Point), Function.Surjective red →
    TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red →
    (∀ n : ℕ, ∀ x, f (red ((a ^ n) x)) = (ψ ^ n) (f (red x))) →
    H'.map (residue O) = Y ∧
    ∃ (b : AddMonoid.End E'.toAffine.Point) (U : Bool × Bool → MvPolynomial Bool F)
      (P : Matrix (Fin 2) (Fin 2) F) (ρ : E'.toAffine.Point →+ Y.toAffine.Point),
      represents E' U b ∧ LiftShortAction E' b P ∧
      P * !![(w.u:F),0;0,(↑w.u⁻¹:F)] = !![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q ∧
      Function.Surjective ρ ∧ TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E' Y ρ ∧
      (∀ x, ρ (b x) = ψ (ρ x)) ∧
      ∃ e : E.toAffine.Point ≃+ E'.toAffine.Point, (∀ x, e (a x) = b (e x)) ∧
        ∀ x, ρ (e x) = f (red x) := by
  intro E H' E' w a T ga Q hQ red sur spec powers
  have hw : w • E = E' := by
    change w • E = (v • H).map (algebraMap O F)
    rw [← WeierstrassCurve.map_variableChange]
    rfl
  obtain ⟨e,b,U,P,he,hb,hU,hP,hm⟩ := transport_actual_conjugate_to E E' w hw a T ga Q hQ
  obtain ⟨ρ,sr,sp,rel,comm⟩ := transport_marked_powers (B := ↥O) O.toSubring.subtype
    (residue O) Subtype.val_injective E E' D Y v e f he hf red spec sur a b ψ hb powers
  refine ⟨?_,b,U,P,ρ,hU,hP,hm,sr,sp,?_,e,hb,rel⟩
  · change (v • H).map (residue O) = Y
    rw [← WeierstrassCurve.map_variableChange,hd]
    exact hv
  · intro x
    have h := comm 1 x
    rw [pow_one,pow_one] at h
    exact h
#print axioms transport_original_marked
end Q484.Crystal
