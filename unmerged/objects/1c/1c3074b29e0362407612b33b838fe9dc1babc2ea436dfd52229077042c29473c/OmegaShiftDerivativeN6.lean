import Q484.Geometry.SmoothChart
import Q484.Geometry.Translations
import Q484.Unnumbered.TranslateCoverN6

namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k]

private theorem shiftSmoothAux (X : Over (Spec (.of k))) (f : X ⟶ X)
    [Smooth f.left] (o a : fieldSource k ⟶ X) (e : o ≫ f = a)
    (U : X.left.Opens) (ha : pointSupport X a ∈ U) (t : Γ(X.left,U))
    (D : Derivation k (Lie.localRing X a) (Lie.localRing X a))
    (hd : D (X.left.presheaf.germ U _ ha t) = 1) :
    ∃ (ho : pointSupport X o ∈ f.left ⁻¹ᵁ U) (v : lieSpace X o),
      germDifferential X o (X.left.presheaf.germ _ _ ho (f.left.app U t)) v = 1 := by
  subst a
  let a := o ≫ f
  let g : Lie.localRing X a →ₐ[k] k :=
    { Lie.augmentation X a with commutes' := Lie.augmentation_constants X a }
  let w : Derivation k (Lie.localRing X a) k :=
    { toLinearMap := g.toLinearMap.comp D.toLinearMap
      map_one_eq_zero' := by
        change g (D 1) = 0
        rw [D.map_one_eq_zero, map_zero]
      leibniz' := by
        intro x y
        change g (D (x * y)) = g x * g (D y) + g y * g (D x)
        rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] }
  obtain ⟨v,hv⟩ := tangentSurjectiveAt_of_smooth f o w
  refine ⟨ha,v,?_⟩
  have h := hv (X.left.presheaf.germ U _ ha t)
  have hmap := f.left.germ_stalkMap_apply U (pointSupport X o) ha t
  refine (congrArg (Lie.eval X o v) hmap.symm).trans (h.trans ?_)
  change g (D (X.left.presheaf.germ U _ ha t)) = 1
  rw [hd,map_one]

theorem omegaShiftDerivativeN6 (A : AbelianVariety k) (a : A.points)
    (U : A.variety.left.Opens) (ha : pointSupport A.variety a.toMul ∈ U)
    (t : Γ(A.variety.left,U))
    (D : Derivation k (Lie.localRing A.variety a.toMul) (Lie.localRing A.variety a.toMul))
    (hd : D (A.variety.left.presheaf.germ U _ ha t) = 1) :
    ∃ (ho : pointSupport A.variety A.origin ∈ (pointTranslation a).left ⁻¹ᵁ U)
      (v : lieSpace A.variety A.origin),
      germDifferential A.variety A.origin (A.variety.left.presheaf.germ _ _ ho
        ((pointTranslation a).left.app U t)) v = 1 := by
  have e : A.origin ≫ pointTranslation a = a.toMul :=
    (pointTranslation_apply a 0).trans (congrArg Additive.toMul (add_zero a))
  letI : IsIso (pointTranslation a) := by
    change IsIso (leftShiftN6 a.toMul).hom
    infer_instance
  letI : IsIso (pointTranslation a).left := (Over.forget _).map_isIso (pointTranslation a)
  exact shiftSmoothAux A.variety (pointTranslation a) A.origin a.toMul e U ha t D hd

#print axioms omegaShiftDerivativeN6
end Q484.Unnumbered

