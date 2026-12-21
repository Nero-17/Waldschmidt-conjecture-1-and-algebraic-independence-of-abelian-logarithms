import Mathlib

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy

variable {S : Scheme} {D U A : Over S} (j : U ⟶ A) [IsOpenImmersion j.left]
    (i : D ⟶ A) (h : Set.range i.left ⊆ Set.range j.left)

noncomputable def sourceLift : D ⟶ U :=
  Over.homMk (IsOpenImmersion.lift j.left i.left h) (by
    rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w i])

@[reassoc]
theorem sourceLift_fac : sourceLift j i h ≫ j = i := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac j.left i.left h

#print axioms sourceLift_fac
end Q484.Crystal.NeroFirstCopy
