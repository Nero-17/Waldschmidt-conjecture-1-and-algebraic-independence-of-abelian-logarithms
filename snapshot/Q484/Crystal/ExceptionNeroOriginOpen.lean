import Q484.Crystal.ExceptionNeroOpenChart

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal

variable {L : Type} [Field L] [IsAlgClosed L]
    (A : Over (Spec (CommRingCat.of L))) [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

set_option backward.isDefEq.respectTransparency false in
noncomputable def exceptionNeroOriginOpen : A.left.Opens := by
  let o : T ⟶ A := 1
  have hc : IsClosed {o.left (IsLocalRing.closedPoint L)} := by
    exact (pointEquivClosedPoint A.hom ⟨o.left, o.w⟩).property
  exact ⟨_, hc.isOpen_compl⟩

variable {A} (V : WeierstrassCurve.Affine L)
    (e : Over.mk (Spec.algebraMap L V.CoordinateRing) ≅
      Over.mk ((exceptionNeroOriginOpen A).ι ≫ A.hom))

noncomputable abbrev exceptionNeroOriginChart :
    Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A :=
  exceptionNeroOpenChart V (exceptionNeroOriginOpen A) e

theorem exceptionNeroOriginChart_image :
    Set.range (exceptionNeroOriginChart V e).left =
      {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ :=
  exceptionNeroOpenChart_range V (exceptionNeroOriginOpen A) e

#print axioms exceptionNeroOriginChart_image
end Q484.Crystal
