import Q484.Crystal.ExceptionNeroOpenPoints

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [IsAlgClosed L]
    {A D : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceImageComplement (j : D ⟶ A)
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (g : T ⟶ A) :
    g.left (IsLocalRing.closedPoint L) ∈ Set.range j.left ↔ g ≠ 1 := by
  rw [image]
  change g.left (IsLocalRing.closedPoint L) ≠ (1 : T ⟶ A).left (IsLocalRing.closedPoint L) ↔ _
  apply not_congr
  constructor
  · intro h
    apply Over.OverMorphism.ext
    exact ext_of_apply_closedPoint_eq A.hom (Over.w g) (Over.w (1 : T ⟶ A)) h
  · exact congrArg (fun x : T ⟶ A => x.left (IsLocalRing.closedPoint L))

#print axioms traceImageComplement
end Q484.Crystal.NeroFirstCopy
