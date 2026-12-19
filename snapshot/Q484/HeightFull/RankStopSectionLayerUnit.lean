import Q484.HeightFull.TorusGalois
import Q484.Readout.Tower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable (K F L : Type) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]

theorem rankStopSectionLayerUnitPoint {J : Type} (z : J → Additive Fˣ) :
    towerArrow K F L ≫ unitPoint K F J z =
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

theorem rankStopSectionLayerUnit {S : Over (Spec (.of K))} [GrpObj S]
    (inc : schemeTorus K Unit ⟶ S) (a : Additive Fˣ) :
    (towerPoints K F L S (Additive.ofMul (unitPoint K F Unit (fun _ => a) ≫ inc))).toMul =
      unitPoint K L Unit (fun _ => Additive.ofMul
        (Units.map (algebraMap F L).toMonoidHom a.toMul)) ≫ inc := by
  change towerArrow K F L ≫ unitPoint K F Unit (fun _ => a) ≫ inc = _
  rw [← Category.assoc,rankStopSectionLayerUnitPoint]

#print axioms rankStopSectionLayerUnit
end Q484.Height
