import Q484.HeightFull.N7BasisPRCoordinates

namespace Q484.HeightFull
open scoped Matrix

/-- Formula (4.4) with the two ordinary coordinates in the stated order. -/
theorem n7SWDefinition {K D I : Type*} [Field K] [AddCommGroup D] [Module K D]
    [Fintype I] [DecidableEq I] (B : Matrix I I K) (q : I → K)
    (ω η : D) (e : D ≃ₗ[K] (Fin 2 → K))
    (hω : e ω = ![1,0]) (hη : e η = ![0,1]) :
    let r := fun i : Bool => if i then -dotProduct q (B.adjugate.mulVec q) else B.det
    let v := B.det • ω - dotProduct q (B.adjugate.mulVec q) • η
    e v 0 = r false ∧ e v 1 = r true ∧
      ∀ (a : K) (w : D), (e w 0 = a * r false ∧ e w 1 = a * r true) ↔ w = a • v := by
  intro r v
  have h0 : e v 0 = r false := by simp [v, r, hω, hη]
  have h1 : e v 1 = r true := by simp [v, r, hω, hη]
  refine ⟨h0,h1,?_⟩
  intro a w
  rw [← h0, ← h1]
  constructor
  · rintro ⟨x,y⟩
    apply e.injective
    rw [map_smul]
    funext i
    fin_cases i
    · exact x
    · exact y
  · rintro rfl
    rw [map_smul]
    exact ⟨rfl,rfl⟩

#print axioms n7SWDefinition
end Q484.HeightFull
