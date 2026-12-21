import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroSpecialN7MarkedPull
import Q484.Crystal.TraceEndRing

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
universe u v
variable {M : Type u} [Category.{v} M]
    {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7MarkedSquare
    (red : M ⥤ Over (Spec (.of L))) {S T : M} (f : S ⟶ T)
    {Y : Over (Spec (.of L))} [GrpObj Y] [LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (m : red.obj S ≅ Y) (n : red.obj T ≅ Y)
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (ypt : (U ⟶ Y) ≃* Multiplicative V.Point)
    (r : traceEndRing V) (c : Y ⟶ Y)
    (hc : ∀ q : U ⟶ Y, (ypt (q ≫ c)).toAdd = r.val (ypt q).toAdd)
    (values : ∀ P : U ⟶ red.obj S, (ypt (P ≫ red.map f ≫ n.hom)).toAdd =
      r.val (ypt (P ≫ m.hom)).toAdd) :
    m.hom ≫ c = red.map f ≫ n.hom := by
  apply (cancel_epi m.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply specialN7PointExt
  intro q
  apply ypt.injective
  have h := values (q ≫ m.inv)
  rw [Category.assoc, Category.assoc q m.inv m.hom, m.inv_hom_id, Category.comp_id] at h
  exact congrArg Multiplicative.ofAdd ((hc q).trans h.symm)

#print axioms specialN7MarkedSquare
end Q484.Crystal.NeroFirstCopy
