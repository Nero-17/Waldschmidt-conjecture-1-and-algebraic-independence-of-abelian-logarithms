import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q484.Curve

universe v
variable {X Y S T U : Scheme.{v}}

noncomputable def treePullbackFiber (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S) :
    {p : T ⟶ X // p ≫ f = u ≫ o} ≃
      {w : T ⟶ pullback f o // w ≫ pullback.snd f o = u} where
  toFun p := ⟨pullback.lift p.val u p.property, pullback.lift_snd _ _ _⟩
  invFun w := ⟨w.val ≫ pullback.fst f o, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, w.property]⟩
  left_inv p := Subtype.ext (pullback.lift_fst _ _ _)
  right_inv w := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans w.property.symm

theorem treePullbackFiber_natural (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S)
    (a : U ⟶ T) (p : {p : T ⟶ X // p ≫ f = u ≫ o}) :
    (treePullbackFiber f o (a ≫ u)
      ⟨a ≫ p.val, by rw [Category.assoc, p.property, Category.assoc]⟩).val =
      a ≫ (treePullbackFiber f o u p).val := by
  apply pullback.hom_ext
  · simp [treePullbackFiber, Category.assoc]
  · simp [treePullbackFiber, Category.assoc]

theorem treePullbackFiber_symm_natural (f : X ⟶ Y) (o : S ⟶ Y) (u : T ⟶ S)
    (a : U ⟶ T) (w : {w : T ⟶ pullback f o // w ≫ pullback.snd f o = u}) :
    ((treePullbackFiber f o (a ≫ u)).symm
      ⟨a ≫ w.val, by rw [Category.assoc, w.property]⟩).val =
      a ≫ ((treePullbackFiber f o u).symm w).val :=
  Category.assoc a w.val (pullback.fst f o)

end Q484.Curve
