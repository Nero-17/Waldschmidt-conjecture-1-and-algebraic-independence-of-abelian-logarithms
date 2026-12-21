import Q484.Crystal.ExceptionNeroTraceScheme
import Q484.Geometry.MonHom

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1800000
variable {L : Type} [Field L] [IsAlgClosed L]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

set_option backward.isDefEq.respectTransparency false in
theorem specialN7PointExt {D A : Over (Spec (.of L))} [IsReduced D.left]
    [LocallyOfFiniteType D.hom] [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
    (f g : D ⟶ A) (h : ∀ p : T ⟶ D, p ≫ f = p ≫ g) : f = g := by
  ext1
  letI : LocallyOfFiniteType (f.left ≫ A.hom) := by rw [Over.w]; infer_instance
  refine ext_of_apply_eq A.hom Set.univ isOpen_univ.isLocallyClosed dense_univ ?_
    ((Over.w f).trans (Over.w g).symm)
  intro x _ hx
  let p := pointOfClosedPoint D.hom x hx
  let q : T ⟶ D := Over.homMk p (pointOfClosedPoint_comp _ _ _)
  have eq : p ≫ f.left = p ≫ g.left := congrArg (fun z : T ⟶ A => z.left) (h q)
  have ep := congrArg (fun z : Spec (.of L) ⟶ A.left => z (IsLocalRing.closedPoint L)) eq
  change f.left (p (IsLocalRing.closedPoint L)) = g.left (p (IsLocalRing.closedPoint L)) at ep
  have hp : p (IsLocalRing.closedPoint L) = x := by
    exact pointOfClosedPoint_apply D.hom x hx (IsLocalRing.closedPoint L)
  rw [hp] at ep
  exact ep

theorem specialN7PointMon (A : Over (Spec (.of L))) [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsSeparated A.hom] [IsReduced (A ⊗ A).left]
    [LocallyOfFiniteType (A ⊗ A).hom] (F : A ⟶ A)
    (r : (T ⟶ A) →* (T ⟶ A)) (h : ∀ p : T ⟶ A, p ≫ F = r p) : IsMonHom F := by
  constructor
  · have hu : (1 : T ⟶ A) ≫ F = 1 := (h 1).trans (map_one r)
    simpa only [CategoryTheory.Hom.one_def, toUnit_unique (toUnit _) (𝟙 _),
      Category.id_comp] using hu
  · have hp : (fst A A * snd A A) ≫ F = (fst A A ≫ F) * (snd A A ≫ F) := by
      apply specialN7PointExt
      intro p
      rw [← Category.assoc, comp_mul, comp_mul, ← Category.assoc p (fst A A),
        ← Category.assoc p (snd A A), h, h, h, map_mul]
    rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp,
      CategoryTheory.Hom.mul_def] at hp
    refine hp.trans ?_
    congr 1

#print axioms specialN7PointExt
#print axioms specialN7PointMon
end Q484.Crystal.NeroFirstCopy
