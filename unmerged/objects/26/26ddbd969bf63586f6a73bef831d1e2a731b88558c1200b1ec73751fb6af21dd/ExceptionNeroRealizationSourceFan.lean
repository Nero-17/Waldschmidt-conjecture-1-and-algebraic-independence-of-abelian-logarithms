import Q484.Crystal.ExceptionNeroRealizationSourceProduct
import Q484.Crystal.ExceptionNeroRealizationSourceFactors
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
open Q484.Geometry Q484.Readout Q484.Division Q484.Height Q484.JointCrystal
open Q484.Quant Q484.Mixed Q484.OneEquation Q484.Scales Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

open CategoryTheory.Limits
noncomputable def sourceFanEquiv {K L I : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} (Y : I → AbelianVariety K)
    (pr : ∀ a, A.variety ⟶ (Y a).variety) [∀ a, IsMonHom (pr a)]
    (lim : IsLimit (Fan.mk A.variety pr))
    (W : I → WeierstrassCurve.Affine K) [DecidableEq L]
    (coord : ∀ a, fieldRows (Y a).variety L ≃+ Point ((W a).baseChange L)) :
    fieldRows A.variety L ≃+ (∀ a, Point ((W a).baseChange L)) where
  toFun x a := coord a (mapFieldPoints (pr a) x)
  invFun z := Additive.ofMul (lim.lift (Fan.mk (Over.mk (fieldSpecMap K L))
    (fun a => ((coord a).symm (z a)).toMul)))
  left_inv x := by
    apply Additive.toMul.injective
    apply lim.hom_ext
    rintro ⟨a⟩
    refine (lim.fac (Fan.mk (Over.mk (fieldSpecMap K L))
      (fun b => ((coord b).symm (coord b (mapFieldPoints (pr b) x))).toMul)) ⟨a⟩).trans ?_
    change ((coord a).symm (coord a (mapFieldPoints (pr a) x))).toMul = x.toMul ≫ pr a
    rw [AddEquiv.symm_apply_apply]
    rfl
  right_inv z := by
    funext a
    apply (coord a).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Additive.toMul.injective
    exact lim.fac (Fan.mk (Over.mk (fieldSpecMap K L))
      (fun b => ((coord b).symm (z b)).toMul)) ⟨a⟩
  map_add' x y := by
    funext a
    simp only [map_add,Pi.add_apply]

end Q484.Crystal.NeroFirstCopy
