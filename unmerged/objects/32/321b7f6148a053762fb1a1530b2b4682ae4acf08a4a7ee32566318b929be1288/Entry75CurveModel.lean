import Q484.CrystalFull.LiftBothMarkings

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull

theorem entry75CurveModel {K : Type*} [Field K] [CharZero K]
    (B : ValuationSubring K) {F M : IntermediateField ℚ K} (inc : F ≤ M)
    (V : WeierstrassCurve (integralPart B.toSubring F)) (hV : V.IsElliptic)
    (E : WeierstrassCurve K)
    (he : V.map (B.toSubring.subtype.comp (integralPart B.toSubring F).subtype) = E) :
    ∃ W₀ : WeierstrassCurve M, W₀.IsElliptic ∧ W₀.map (algebraMap M K) = E := by
  let j : integralPart B.toSubring F →+* M :=
    (B.toSubring.subtype.comp (integralPart B.toSubring F).subtype).codRestrict M.toSubfield
      (fun x => inc (show B.toSubring.subtype x.val ∈ F from x.property))
  letI := hV
  refine ⟨V.map j, inferInstance, ?_⟩
  rw [WeierstrassCurve.map_map]
  exact he

#print axioms entry75CurveModel
end Q484.JointCrystal
