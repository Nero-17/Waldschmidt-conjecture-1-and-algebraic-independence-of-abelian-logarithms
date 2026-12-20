import Q484.HeightFull.ActionCubicJin
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {X : Over (Spec (.of K))} [GrpObj X] [IsCommMonObj X]

/-- Milne AVs, Corollary 2.2, specialized to the square of an abelian variety. -/
def ActionSquareRigidity (Y : Over (Spec (.of K))) [GrpObj Y] [IsCommMonObj Y] : Prop :=
  ∀ op : Y ⊗ Y ⟶ Y, (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ Y ⊗ Y) ≫ op = 1 → IsMonHom op

theorem actionArchAxes (op : X ⊗ X ⟶ X)
    (left : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift x (1 : T ⟶ X) ≫ op = x)
    (right : ∀ (T : Over (Spec (.of K))) (x : T ⟶ X), lift (1 : T ⟶ X) x ≫ op = x)
    (rigid : ActionSquareRigidity X) (T : Over (Spec (.of K))) (x y : T ⟶ X) :
    lift x y ≫ op = x*y := by
  haveI : IsMonHom op := by
    apply rigid op
    have h : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ X ⊗ X) = lift (1 : _ ⟶ X) (1 : _ ⟶ X) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst,MonObj.one_comp]
      · rw [lift_snd,MonObj.one_comp]
    rw [h]
    exact left _ _
  have h : lift x y = lift x (1 : T ⟶ X) * lift (1 : T ⟶ X) y := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [MonObj.mul_comp,lift_fst,lift_fst,lift_fst,mul_one]
    · rw [MonObj.mul_comp,lift_snd,lift_snd,lift_snd,one_mul]
  rw [h,MonObj.mul_comp,left,right]

#print axioms actionArchAxes
end Q484.HeightFull
