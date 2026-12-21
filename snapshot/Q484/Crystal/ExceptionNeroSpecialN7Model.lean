import Q484.Crystal.ExceptionNeroSpecialN7Root
import Q484.Crystal.ExceptionNeroSpecialN7Scale
import Q484.Crystal.ExceptionNeroSpecialN7Tangent
import Q484.Crystal.ExceptionNeroSpecialN7Equiv

namespace Q484.Crystal
open WeierstrassCurve NeroFirstCopy
set_option maxHeartbeats 1500000

theorem specialN7Model {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    [Infinite L] [CharP L 3] (W D : WeierstrassCurve L) [W.IsElliptic] [D.IsElliptic]
    (hd : D = ⟨0,0,0,-1,0⟩)
    (ss : ∀ P : W.toAffine.Point, (3 : ℕ) • P = 0 → P = 0) :
    ∃ v : VariableChange L, v • W = D ∧ ∃ e : W.toAffine.Point ≃+ D.toAffine.Point,
      TraceRationalMap e.toAddMonoidHom ∧ TraceRationalMap e.symm.toAddMonoidHom := by
  obtain ⟨u,h₁,h₃⟩ := specialN7CompleteSquare W
  have h₂ : (u • W).a₂ = 0 := by
    by_contra ne
    obtain ⟨x,y,h,hy,ht⟩ := specialN7Root _ h₁ h₃ ne
    obtain ⟨P,hP,h3⟩ := exceptionNeroSpecialN7TangentExists _ h₁ h₃ h hy ht
    obtain ⟨e,_,_⟩ := specialN7Equiv W (u • W) u rfl
    apply hP
    apply e.symm.injective
    rw [map_zero]
    apply ss
    rw [← map_nsmul,h3,map_zero]
  obtain ⟨v,hv⟩ := specialN7Scale _ h₁ h₂ h₃
  have he : (v * u) • W = D := by rw [mul_smul,hv,hd]
  exact ⟨v * u,he,specialN7Equiv W D _ he⟩

#print axioms specialN7Model
end Q484.Crystal
