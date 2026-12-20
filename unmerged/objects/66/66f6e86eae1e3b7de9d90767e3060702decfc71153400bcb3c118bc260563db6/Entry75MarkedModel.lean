import Q484.CrystalFull.LiftShortActionsGL
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing
set_option maxHeartbeats 1800000

theorem entry75MarkedModel {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] (F : IntermediateField ℚ K)
    (V : WeierstrassCurve (integralPart B.toSubring F))
    (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D Y : WeierstrassCurve (ResidueField B)) [D.IsElliptic] [Y.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (hV : V.IsElliptic)
    (he : V.map (B.toSubring.subtype.comp (integralPart B.toSubring F).subtype) = E)
    (hd : V.map ((residue B).comp (integralPart B.toSubring F).subtype) = D)
    (ha : represents E (MvPolynomial.map (B.toSubring.subtype.comp
      (integralPart B.toSubring F).subtype) ∘ U) a)
    (v : WeierstrassCurve.VariableChange (integralPart B.toSubring F))
    (hv : v.map ((residue B).comp (integralPart B.toSubring F).subtype) • D = Y)
    (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : let v₀ := v.map ((residue B).comp (integralPart B.toSubring F).subtype)
          ∀ x : D.toAffine.Point, x ≠ 0 →
            affineCoords Y.toAffine (f x) false = traceChangeX v₀ (affineCoords D.toAffine x false) ∧
            affineCoords Y.toAffine (f x) true = traceChangeY v₀ (affineCoords D.toAffine x false)
              (affineCoords D.toAffine x true)) :
    let j := (integralPart B.toSubring F).subtype
    let H : WeierstrassCurve B := V.map j
    let w : WeierstrassCurve.VariableChange B := v.map j
    H.IsElliptic ∧ H.map (algebraMap B K) = E ∧ H.map (residue B) = D ∧
    w.map (residue B) • D = Y ∧
    represents E (MvPolynomial.map (algebraMap B K) ∘ (MvPolynomial.map j ∘ U)) a ∧
    ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX (w.map (residue B)) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (w.map (residue B)) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true) := by
  intro j H w
  letI := hV
  refine ⟨inferInstanceAs (V.map j).IsElliptic, (WeierstrassCurve.map_map _ _ _).trans he,
    (WeierstrassCurve.map_map _ _ _).trans hd,hv,?_,hf⟩
  have eq : MvPolynomial.map (algebraMap B K) ∘ (MvPolynomial.map j ∘ U) =
      MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U := by
    funext ij
    simp only [Function.comp_apply, MvPolynomial.map_map]
    rfl
  rw [eq]
  exact ha

#print axioms entry75MarkedModel
end Q484.JointCrystal
