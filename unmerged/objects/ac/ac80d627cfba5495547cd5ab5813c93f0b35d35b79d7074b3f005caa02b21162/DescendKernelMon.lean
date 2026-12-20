import Q484.HeightFull.GoodOpenGroup
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj MonoidalCategory
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

theorem descendKernelMon {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
    (h : k ≫ t = b) (X : Over S) [GrpObj X] :
    IsMonHom (goodOpenIso X t k b h).inv := by
  subst b
  have he : (goodOpenIso X t k (k ≫ t) rfl).inv =
      (Over.pullbackComp k t).hom.app X := by simp [goodOpenIso]
  rw [he]
  infer_instance

#print axioms descendKernelMon
end Q484.HeightFull
