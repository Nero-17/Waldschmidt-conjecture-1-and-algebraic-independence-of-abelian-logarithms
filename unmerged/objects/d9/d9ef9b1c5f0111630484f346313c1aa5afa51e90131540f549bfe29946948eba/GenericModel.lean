import Q484.Readout.SchemeGrid
import Q484.HeightFull.GenericCompare
import Q484.HeightFull.ModelMultiply
import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout
noncomputable section

variable {K H O : Type} [Field K] [Field H] [Algebra K H] [CommRing O] [Algebra O H]
  (B : Over (Spec (.of K))) [GrpObj B] (Y : Over (Spec (.of O))) [GrpObj Y]
  (e : (Over.pullback (fieldSpecMap K H)).obj B ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj Y) [IsMonHom e.hom]

def modelGenericMap : integralPoints Y →+ fieldRows B H :=
  (genericCompare B Y _ _ e (𝟙 _) (fieldSpecMap K H)
    (Spec.map (CommRingCat.ofHom (algebraMap O H))) (Category.id_comp _)
    (Category.id_comp _)).symm.toAddMonoidHom.comp (restrictPoints Y (modelArrow (algebraMap O H)))

variable (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]

def geometricCompare : fieldRows B Ω ≃+ schemePoints Y (Over.mk
    (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))) :=
  genericCompare B Y _ _ e (fieldSpecMap H Ω) (fieldSpecMap K Ω) _
    (Over.w (towerArrow K H Ω)) (Spec.map_comp (CommRingCat.ofHom (algebraMap O H))
      (CommRingCat.ofHom (algebraMap H Ω))).symm

theorem modelGenericMap_extension (u : integralPoints Y) :
    geometricCompare B Y e Ω (towerPoints K H Ω B (modelGenericMap B Y e u)) =
      restrictPoints Y (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) u := by
  have hv : fieldSpecMap H Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap O H)) =
      Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap O H)) (CommRingCat.ofHom (algebraMap H Ω))).symm
  let b : Over.mk (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H)))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap O H))) := Over.homMk _ hv
  unfold geometricCompare towerPoints
  refine (genericCompare_natural B Y _ _ e (𝟙 _) (fieldSpecMap K H)
    (Spec.map (CommRingCat.ofHom (algebraMap O H))) (Category.id_comp _) (Category.id_comp _)
    (fieldSpecMap H Ω) _ _ (Over.w (towerArrow K H Ω)) hv (towerArrow K H Ω) b rfl (Category.comp_id _) (modelGenericMap B Y e u)).trans ?_
  simp only [modelGenericMap,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change fieldSpecMap H Ω ≫ (Spec.map (CommRingCat.ofHom (algebraMap O H)) ≫ u.toMul.left) =
    Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))) ≫ u.toMul.left
  rw [← Category.assoc,hv]

end
end Q484.Height


