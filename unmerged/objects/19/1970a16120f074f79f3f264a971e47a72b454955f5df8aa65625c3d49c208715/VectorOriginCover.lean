import Mathlib

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem vectorOriginCover {A : Scheme} (U O : A.Opens)
    (s w h a b : Γ(O.toScheme,⊤)) (eqh : h = 1 - a*s*w - b*w^2)
    (basic : O.ι ⁻¹ᵁ U = O.toScheme.basicOpen w) (cover : U ⊔ O = ⊤) :
    U ⊔ O.ι ''ᵁ (O.toScheme.basicOpen h) = ⊤ := by
  apply top_unique
  intro x hx
  rw [← cover] at hx
  rcases hx with hu|ho
  · exact Or.inl hu
  let y : O.toScheme := ⟨x,ho⟩
  have e : (a*s+b*w)*w+h = 1 := by rw [eqh]; ring
  have hh : y ∈ O.toScheme.basicOpen w ∨ y ∈ O.toScheme.basicOpen h := by
    simp only [Scheme.mem_basicOpen'']
    let g := (O.toScheme.presheaf.germ ⊤ y (by trivial)).hom
    have he : g (a*s+b*w) * g w + g h = 1 := by
      rw [← map_mul,← map_add,e,map_one]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one he with hw|hu
    · exact Or.inl ⟨by trivial,isUnit_of_mul_isUnit_right hw⟩
    · exact Or.inr ⟨by trivial,hu⟩
  rw [← basic] at hh
  rcases hh with hw|hh
  · exact Or.inl hw
  · exact Or.inr ⟨y,hh,rfl⟩

#print axioms vectorOriginCover
end Q484.HeightFull
