import Q484.JointCrystal.Entry75PresentationChange
import Q484.JointCrystal.Entry75VariablePoints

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
  all_goals simp [W, entry75ToShort, WeierstrassCurve.b₂] <;> ring

theorem entry75PresentationShort [Y.IsElliptic] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] [DecidableEq L] [Algebra K L] [Algebra L ℂ] [Algebra K ℂ] :
    let W := entry75ToShort Y • Y
    W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0 ∧ W.IsElliptic ∧
    (entry75ToShort Y)⁻¹ • W = Y ∧
    ∀ r : CurvePresentation W.toAffine L,
      (letI := weierstrassAction W.toAffine L
       ∀ (g : L ≃ₐ[K] L) y, r.b (g • y) = g • r.b y) →
      ∃ s : CurvePresentation Y.toAffine L, s.A = r.A ∧ s.Λ = r.Λ ∧
        (letI := weierstrassAction Y.toAffine L
         ∀ (g : L ≃ₐ[K] L) y, s.b (g • y) = g • s.b y) := by
  intro W
  obtain ⟨h₁,h₂,h₃,eq⟩ := entry75ShortModel Y
  letI : W.IsElliptic := inferInstanceAs (entry75ToShort Y • Y).IsElliptic
  refine ⟨h₁,h₂,h₃,inferInstance,eq,?_⟩
  intro r hb
  obtain ⟨e,c,he⟩ := entry75VariablePoints W Y _ eq L
  exact ⟨entry75PresentationChange r e c,rfl,rfl,entry75PresentationChangeGalois r e c hb he⟩

#print axioms entry75PresentationShort
end
end Q484.JointCrystal
