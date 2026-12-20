import Q484.HeightFull.GenericModel
import Q484.HeightFull.GenericTarget
import Q484.HeightFull.IntegralProduct

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout
noncomputable section
variable {K H O Ω I : Type} [Field K] [Field H] [Algebra K H] [CommRing O] [Algebra O H]
  [Field Ω] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]
  {G B : Over (Spec (.of K))} [GrpObj G] [GrpObj B]
  {X Y Z : Over (Spec (.of O))} [GrpObj X] [GrpObj Y] [GrpObj Z]
  [IsCommMonObj X] [IsCommMonObj Y] [IsCommMonObj Z]
  (e : (Over.pullback (fieldSpecMap K H)).obj G ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj X) [IsMonHom e.hom]
  (d : (Over.pullback (fieldSpecMap K H)).obj B ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj Y) [IsMonHom d.hom]

set_option maxHeartbeats 2000000 in
theorem modelGenericMap_projection
    (π : X ⟶ Z) [IsMonHom π] (pr : I → (Z ⟶ Y)) [∀ s, IsMonHom (pr s)]
    (a : I → (G ⟶ B)) (p : fieldRows G Ω →+ (I → fieldRows B Ω))
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ a s)
    (square : ∀ s, (Over.pullback (fieldSpecMap K H)).map (a s) ≫ d.hom =
      e.hom ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map (π ≫ pr s))
    (y : integralPoints X) (s : I) :
    p (towerPoints K H Ω G (modelGenericMap G X e y)) s =
      towerPoints K H Ω B (modelGenericMap B Y d (integralProjection π pr y s)) := by
  apply (geometricCompare B Y d Ω).injective
  rw [modelGenericMap_extension]
  have hp' (x : fieldRows G Ω) : p x s = Additive.ofMul (x.toMul ≫ a s) :=
    congrArg Additive.ofMul (hp x s)
  rw [hp']
  refine (genericCompare_target _ _ e d (fieldSpecMap H Ω) (fieldSpecMap K Ω)
    (Spec.map (CommRingCat.ofHom ((algebraMap H Ω).comp (algebraMap O H))))
    (Over.w (towerArrow K H Ω)) (Spec.map_comp (CommRingCat.ofHom (algebraMap O H))
      (CommRingCat.ofHom (algebraMap H Ω))).symm (a s) (π ≫ pr s) (square s)
    (towerPoints K H Ω G (modelGenericMap G X e y))).trans ?_
  change Additive.ofMul ((geometricCompare G X e Ω
    (towerPoints K H Ω G (modelGenericMap G X e y))).toMul ≫ π ≫ pr s) = _
  rw [modelGenericMap_extension]
  apply congrArg Additive.ofMul
  change (_ ≫ y.toMul) ≫ π ≫ pr s =
    modelArrow ((algebraMap H Ω).comp (algebraMap O H)) ≫ (y.toMul ≫ π) ≫ pr s
  simp only [Category.assoc]

end
end Q484.Height
