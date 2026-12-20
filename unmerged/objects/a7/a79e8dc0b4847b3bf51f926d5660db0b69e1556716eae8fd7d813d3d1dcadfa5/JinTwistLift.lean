import Q484.JointCrystal.JinTwistGroup
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (σ : L ≃ₐ[K] L) {H V : Over (Spec (.of L))}
local notation "G" => Over.pullback (jinSigma σ)

theorem jinTwistPoint_pull (x : fieldSource L ⟶ H) :
    jinTwistPoint σ x = jinTwistPoint σ (𝟙 (fieldSource L)) ≫ (G).map x := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext (g := jinSigma σ) (f := H.hom)
  · have hx : ((G).map x).left ≫ pullback.fst H.hom (jinSigma σ) =
        pullback.fst (fieldSource L).hom (jinSigma σ) ≫ x.left := pullback.lift_fst _ _ _
    have hi : (jinTwistPoint σ (𝟙 (fieldSource L))).left ≫
        pullback.fst (fieldSource L).hom (jinSigma σ) =
        (galoisArrow σ).left ≫ (𝟙 (Spec (.of L))) := pullback.lift_fst _ _ _
    rw [Over.comp_left,Category.assoc,hx,← Category.assoc,hi]
    have eq : (galoisArrow σ).left ≫ (𝟙 (Spec (.of L))) = (galoisArrow σ).left :=
      Category.comp_id (galoisArrow σ).left
    rw [eq]
    exact pullback.lift_fst _ _ _
  · exact (Over.w (jinTwistPoint σ x)).trans (Over.w _).symm

variable [GrpObj H] [GrpObj V]
theorem jinTwistPoint_mul (x y : fieldSource L ⟶ H) :
    jinTwistPoint σ (x*y) = jinTwistPoint σ x * jinTwistPoint σ y := by
  rw [jinTwistPoint_pull σ (x*y),jinTwistPoint_pull σ x,jinTwistPoint_pull σ y,Functor.map_mul,MonObj.comp_mul]

def jinTwistLift (δ : jinTwistBase σ H ⟶ V) [IsMonHom δ] :
    schemePoints H (fieldSource L) →+ schemePoints V (fieldSource L) :=
  AddMonoidHom.mk' (fun x => Additive.ofMul (jinTwistPoint σ x.toMul ≫ δ)) (by
    intro x y
    change Additive.ofMul (jinTwistPoint σ (x.toMul*y.toMul) ≫ δ) = _
    rw [jinTwistPoint_mul,MonObj.mul_comp]
    rfl)

theorem jinTwistLift_apply (δ : jinTwistBase σ H ⟶ V) [IsMonHom δ]
    (x : schemePoints H (fieldSource L)) :
    jinTwistLift σ δ x = Additive.ofMul (jinTwistPoint σ x.toMul ≫ δ) := rfl
#print axioms jinTwistLift
end
end Q484.JointCrystal


