import Q484.HeightFull.GoodLineCanonical
import Q484.HeightFull.LineKernel
import Q484.HeightFull.TorusProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry IntegralTorus
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {O J : Type} [CommRing O] {X Z : Over (Spec (.of O))} [GrpObj Z]

noncomputable def goodLineAxis {L : Over Z.left}
    (e : schemeTorus O Unit ≅ pullback (lineProjection Z L) (1 : Over.mk (𝟙 _) ⟶ Z)) :
    schemeTorus O Unit ⟶ lineFactor Z L :=
  e.hom ≫ pullback.fst _ _

theorem goodLineAxis_kernel {L : Over Z.left}
    (e : schemeTorus O Unit ≅ pullback (lineProjection Z L) (1 : Over.mk (𝟙 _) ⟶ Z)) :
    IsPullback (goodLineAxis e) (lineBase _) (lineProjection Z L) 1 := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl (lineBase_unique _ _)
  rw [goodLineAxis, Category.assoc, pullback.condition, ← Category.assoc, lineBase_unique
    (e.hom ≫ pullback.snd _ _) (lineBase _)]

theorem goodLineKernel (π : X ⟶ Z) (L : J → Over Z.left)
    (e : Over.mk π.left ≅ ∏ᶜ L)
    (rigid : ∀ j, schemeTorus O Unit ≅ pullback (lineProjection Z (L j)) (1 : Over.mk (𝟙 _) ⟶ Z)) :
    ∃ c : schemeTorus O J ⟶ X, IsPullback c (lineBase _) π 1 ∧
      ∀ j, c ≫ lineComponent π (e.hom ≫ Pi.π L j) =
        torusProjection O J j ≫ goodLineAxis (rigid j) :=
  lineProduct_kernel (M := fun _ : J => schemeTorus O Unit)
    π L (fun j => e.hom ≫ Pi.π L j) (goodLineFanIso e) (torusProjection O J)
    (torusFan O J) (fun j => goodLineAxis (rigid j)) (fun _ => lineBase _)
    (fun j => goodLineAxis_kernel (rigid j))

end Q484.Height
