import Q484.HeightFull.TorusGalois
import Q484.Geometry.FieldTopology

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem markedUnitTower (K F L J : Type) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L] (z : J → Additive Fˣ) :
    fieldTowerArrow K F L ≫ unitPoint K F J z =
      unitPoint K L J (fun j => Additive.ofMul
        (Units.map (algebraMap F L).toMonoidHom (z j).toMul)) := by
  have h : (IsScalarTower.toAlgHom K F L).comp (torusPoint (K := K) (fun i => (z i).toMul)) =
      torusPoint (K := K) (fun i => Units.map (algebraMap F L).toMonoidHom (z i).toMul) := by
    apply (torusRepresentable (K := K) («ι» := J) (L := L)).symm.injective
    funext i
    apply Units.ext
    change algebraMap F L (torusPoint (K := K) (fun i => (z i).toMul) (torusVariable (i,true))) =
      torusPoint (K := K) (fun i => Units.map (algebraMap F L).toMonoidHom
        (z i).toMul) (torusVariable (i,true))
    rw [torusPoint_var, torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

theorem markedChartKernel {K F : Type} [Field K] [Field F]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (κ : p.ker ≃+ Additive Fˣ) (inc : schemeTorus K Unit ⟶ T)
    (i : Additive ℂˣ →+ schemePoints T (Over.mk (fieldSpecMap K ℂ)))
    (hi : ∀ a, (i a).toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc)
    (hk : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (m : Additive Fˣ) :
    restrictPoints T (fieldTowerArrow K F ℂ) (κ.symm m).val =
      i (Additive.ofMul (Units.map (algebraMap F ℂ).toMonoidHom m.toMul)) := by
  apply Additive.toMul.injective
  change fieldTowerArrow K F ℂ ≫ (κ.symm m).val.toMul = _
  rw [hk,← Category.assoc,markedUnitTower,hi]

#print axioms markedChartKernel
end Q484.HeightFull
