import Q484.JointCrystal.JinTwistPic
import Q484.JointCrystal.Entry75JinBaerKappa
import Q484.JointCrystal.CurveProductExact
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] {T : Over (Spec (.of L))} [GrpObj T] [IsCommMonObj T]
    (A : AbelianVariety L) (N : ℕ)
attribute [local instance] curve_multiply_hom

def jinSplitFrame (T : Over (Spec (.of L))) [GrpObj T] [IsCommMonObj T]
    [GrpObj (T ⨯ A.variety)] [IsCommMonObj (T ⨯ A.variety)] :
    JinExtensionFrame T A.variety where
  total := T ⨯ A.variety
  i := prod.lift (𝟙 T) 1
  p := prod.snd

variable (E : JinExtensionFrame T A.variety)
    {W : Over (Spec (.of L))} [GrpObj W] [IsCommMonObj W]
    (u : W ⟶ E.total) (v : W ⟶ A.variety)
    (sq : IsPullback u v E.p (A.multiplication (N:ℤ))) (hz : E.i ≫ E.p = 1)

def jinMultiplyFrame : JinExtensionFrame T A.variety where
  total := W
  i := sq.lift E.i 1 (by rw [hz,MonObj.one_comp])
  p := v

theorem jinPullSplit [GrpObj (T ⨯ A.variety)] [IsCommMonObj (T ⨯ A.variety)]
    [IsMonHom (prod.fst : T ⨯ A.variety ⟶ T)] [IsMonHom (prod.snd : T ⨯ A.variety ⟶ A.variety)] [IsMonHom u] {B : Type} [AddCommGroup B]
    (extensions : Set (Quotient (jinExtensionSetoid T A.variety)))
    (pic : Quotient (jinExtensionSetoid T A.variety) → B)
    (faithful : Set.InjOn pic extensions)
    (split : jinExtensionClass (jinSplitFrame A T) ∈ extensions)
    (pull : jinExtensionClass (jinMultiplyFrame A N E u v sq hz) ∈ extensions)
    (zero : pic (jinExtensionClass (jinSplitFrame A T)) = 0)
    (mul : pic (jinExtensionClass (jinMultiplyFrame A N E u v sq hz)) =
      N • pic (jinExtensionClass E))
    (killed : N • pic (jinExtensionClass E) = 0) :
    ∃ sectionMap : A.variety ⟶ E.total, IsMonHom sectionMap ∧
      sectionMap ≫ E.p = A.multiplication (N:ℤ) := by
  have eq := faithful split pull (by rw [zero,mul,killed])
  obtain ⟨δ,hδ,_,_,hproj⟩ := (show jinExtensionRel (jinSplitFrame A T)
    (jinMultiplyFrame A N E u v sq hz) from Quotient.exact eq)
  let d : T ⨯ A.variety ⟶ W := δ.hom
  haveI : IsMonHom d := hδ
  have proj : d ≫ v = prod.snd := hproj
  letI : IsMonHom (prod.lift (1 : A.variety ⟶ T) (𝟙 A.variety)) := by
    apply curve_product_inc_hom
  refine ⟨prod.lift (1 : A.variety ⟶ T) (𝟙 A.variety) ≫ d ≫ u,by infer_instance,?_⟩
  rw [Category.assoc,Category.assoc,sq.w,← Category.assoc d,proj,prod.lift_snd_assoc,Category.id_comp]

#print axioms jinPullSplit
end
end Q484.JointCrystal
