import Q484.HeightFull.ActionRankColimit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 1800000

/-- Hypotheses on the affine system used for Stacks 01ZM and 081C. -/
theorem actionRankLimitSystem (K : Type) [Field K] [NumberField K] :
    Nonempty (IsLimit (actionRankCone K)) ∧
    (∀ i, IsAffine ((actionRankDiagram K).obj i)) ∧
    (∀ i j (f : i ⟶ j), IsAffineHom ((actionRankDiagram K).map f)) := by
  refine ⟨⟨actionRankLimit K⟩,?_,?_⟩
  · intro i
    change IsAffine (Spec ((actionRankRings K).obj i.unop))
    infer_instance
  · intro i j f
    change IsAffineHom (Spec.map ((actionRankRings K).map f.unop))
    infer_instance

#print axioms actionRankLimitSystem
end Q484.HeightFull
