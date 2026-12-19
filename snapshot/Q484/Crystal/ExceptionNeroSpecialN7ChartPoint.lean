import Q484.Crystal.ExceptionNeroSpecialN7PointExt
import Q484.Crystal.ExceptionNeroSpecialN7Functor

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7ChartPointUnique [AlgebraicGeometry.IsReduced (A ⊗ A).left] [LocallyOfFiniteType (A ⊗ A).hom]
    (pts : (T ⟶ A) ≃* Multiplicative V.Point)
    (s : traceEndRing V)
    (hex : ∃ F : A ⟶ A, ∀ x : T ⟶ A,
      (pts (x ≫ F)).toAdd = s.val (pts x).toAdd) :
    ∃! F : A ⟶ A, IsMonHom F ∧ ∀ x : T ⟶ A,
      (pts (x ≫ F)).toAdd =
        s.val (pts x).toAdd := by

  obtain ⟨F,hF⟩ := hex
  have inj : Function.Injective (fun p => (pts p).toAdd) := by
    intro p q e
    apply pts.injective
    exact congrArg Multiplicative.ofAdd e
  have mh : IsMonHom F := by
    let r : (T ⟶ A) →* (T ⟶ A) :=
      { toFun := fun p => p ≫ F
        map_one' := by
          apply inj
          change (pts ((1 : T ⟶ A) ≫ F)).toAdd = (pts 1).toAdd
          rw [hF]
          simp
        map_mul' := by
          intro p q
          apply inj
          change (pts ((p * q) ≫ F)).toAdd = (pts ((p ≫ F) * (q ≫ F))).toAdd
          rw [hF, map_mul pts, map_mul pts]
          change s.val ((pts p).toAdd + (pts q).toAdd) =
            (pts (p ≫ F)).toAdd + (pts (q ≫ F)).toAdd
          rw [hF,hF,map_add] }
    exact specialN7PointMon A F r (fun _ => rfl)
  refine ⟨F,⟨mh,hF⟩,?_⟩
  intro G hG
  apply specialN7PointExt
  intro x
  exact inj ((hG.2 x).trans (hF x).symm)

#print axioms specialN7ChartPointUnique
end Q484.Crystal.NeroFirstCopy
