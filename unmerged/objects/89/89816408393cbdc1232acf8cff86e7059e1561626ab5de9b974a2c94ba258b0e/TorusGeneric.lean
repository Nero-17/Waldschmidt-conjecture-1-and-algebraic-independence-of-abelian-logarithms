import Q484.HeightFull.TorusChange
import Q484.HeightFull.GenericModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height

open Q484.Geometry Q484.Readout IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem pullPoints_unit {R H L J : Type} [CommRing R] [CommRing H] [CommRing L]
    [Algebra R H] [Algebra H L] [Algebra R L] [IsScalarTower R H L]
    {X : Over (Spec (.of R))} [GrpObj X] (a : schemeTorus R J ⟶ X)
    (hu : Spec.map (CommRingCat.ofHom (algebraMap H L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R H)) =
      Spec.map (CommRingCat.ofHom (algebraMap R L))) (z : J → Additive Lˣ) :
    (pullPoints X _ _ _ hu (Additive.ofMul (unitPoint R L J z ≫ a))).toMul =
      unitPoint H L J z ≫ torusLift R H J ≫
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R H)))).map a := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [pullPoints_fst, ← Category.assoc, Over.comp_left, Category.assoc]
    have h : ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R H)))).map a).left ≫
        pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap R H))) =
        pullback.fst (schemeTorus R J).hom (Spec.map (CommRingCat.ofHom (algebraMap R H))) ≫ a.left :=
      pullback.lift_fst _ _ _
    rw [h, ← Category.assoc, unitPoint_lift]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

variable {K H O Ω J : Type} [Field K] [Field H] [Algebra K H] [CommRing O] [Algebra O H]
  [Field Ω] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]
  {G : Over (Spec (.of K))} [GrpObj G] {X : Over (Spec (.of O))} [GrpObj X]
  (e : (Over.pullback (fieldSpecMap K H)).obj G ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj X) [IsMonHom e.hom]

theorem modelGenericMap_toric (a : schemeTorus K J ⟶ G) (b : schemeTorus O J ⟶ X)
    (comm : torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map a ≫ e.hom =
      torusLift O H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map b)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (hi : ∀ z, (i z).toMul = unitPoint K Ω J z ≫ a)
    (torusO : (J → Additive Oˣ) →+ integralPoints X)
    (tor : ∀ z, (torusO z).toMul = unitSections O J z ≫ b)
    (z : J → Additive Oˣ) :
    towerPoints K H Ω G (modelGenericMap G X e (torusO z)) =
      i (fun j => Additive.ofMul
        (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z j).toMul)) := by
  let _ : Algebra O Ω := ((algebraMap H Ω).comp (algebraMap O H)).toAlgebra
  have : IsScalarTower O H Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let w := fun j => Additive.ofMul (Units.map (algebraMap O Ω).toMonoidHom (z j).toMul)
  have hu : fieldSpecMap H Ω ≫ fieldSpecMap K H = fieldSpecMap K Ω := Over.w (towerArrow K H Ω)
  have hv : fieldSpecMap H Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap O H)) =
      Spec.map (CommRingCat.ofHom (algebraMap O Ω)) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap O H)) (CommRingCat.ofHom (algebraMap H Ω))).symm
  apply (geometricCompare G X e Ω).injective
  rw [modelGenericMap_extension]
  have h : restrictPoints X (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) (torusO z) =
      Additive.ofMul (unitPoint O Ω J w ≫ b) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ≫ (torusO z).toMul.left = _
    rw [tor, Over.comp_left, ← Category.assoc, unitSections_change]
    rfl
  rw [h]
  change _ = genericCompare G X _ _ e _ _ _ hu hv (i w)
  have hi' : i w = Additive.ofMul (unitPoint K Ω J w ≫ a) :=
    Additive.toMul.injective (hi w)
  rw [hi']
  apply (pullPoints X _ _ _ hv).injective
  simp only [genericCompare, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  change _ = (pullPoints G _ _ _ hu (Additive.ofMul (unitPoint K Ω J w ≫ a))).toMul ≫ e.hom
  rw [pullPoints_unit b hv, pullPoints_unit a hu, Category.assoc, Category.assoc, comm]

end Q484.Height
