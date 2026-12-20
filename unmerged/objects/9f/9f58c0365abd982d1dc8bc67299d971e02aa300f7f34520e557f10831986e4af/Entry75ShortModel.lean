import Q484.JointCrystal.Entry75PresentationChange


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open WeierstrassCurve Q484.Height Q484.Geometry
noncomputable section
variable {K : Type} [Field K] [CharZero K] (Y : WeierstrassCurve K)

def entry75ToShort : VariableChange K :=
  ⟨1, -Y.b₂/12, -Y.a₁/2, -(Y.a₃ + (-Y.b₂/12)*Y.a₁)/2⟩

theorem entry75ShortModel :
    let W := entry75ToShort Y • Y
    W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ (entry75ToShort Y)⁻¹ • W = Y := by
  intro W
  refine ⟨?_,?_,?_,inv_smul_smul _ _⟩
  all_goals simp [W, entry75ToShort, variableChange_def, WeierstrassCurve.b₂] <;> ring

end
end Q484.JointCrystal

