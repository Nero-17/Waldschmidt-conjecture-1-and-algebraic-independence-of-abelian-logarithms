import Q484.HeightFull.TorusGalois
import Q484.Readout.Tower
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open IntegralTorus Q484.Geometry Q484.Readout
variable {K M L : Type} [Field K] [Field M] [Field L] [Algebra K M] [Algebra K L]
  [Algebra M L] [IsScalarTower K M L]
set_option maxHeartbeats 1400000

theorem poleTowerPoint (K : Type) [Field K] [Algebra K M] [Algebra K L] [IsScalarTower K M L]
    (t : Additive Mˣ) :
    towerArrow K M L ≫ unitPoint K M Unit (fun _ => t) =
    unitPoint K L Unit (fun _ => Additive.ofMul (Units.map (algebraMap M L).toMonoidHom t.toMul)) := by
  let f := (IsScalarTower.toAlgHom K M L).comp (torusPoint (K := K) (fun _ : Unit => t.toMul))
  have h : f = torusPoint (K := K) (fun _ : Unit =>
      Units.map (algebraMap M L).toMonoidHom t.toMul) := by
    apply (torusRepresentable (K := K) («ι» := Unit) (L := L)).symm.injective
    funext i
    apply Units.ext
    change algebraMap M L (torusPoint (K := K) (fun _ : Unit => t.toMul) (torusVariable (i,true))) =
      torusPoint (K := K) (fun _ : Unit => Units.map (algebraMap M L).toMonoidHom t.toMul)
        (torusVariable (i,true))
    rw [torusPoint_var,torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

theorem poleTowerUnit {G T : Over (Spec (.of K))} [GrpObj G] [GrpObj T]
    (lT : G ⟶ T) [IsMonHom lT] (inc : schemeTorus K Unit ⟶ T)
    (emb : Additive Lˣ →+ schemePoints T (Over.mk (fieldSpecMap K L)))
    (inj : Function.Injective emb) (he : ∀ u, (emb u).toMul = unitPoint K L Unit (fun _ => u) ≫ inc)
    (z : schemePoints G (Over.mk (fieldSpecMap K M))) (t : Additive Mˣ) (w : Additive Lˣ)
    (hz : (mapFieldPoints lT z).toMul = unitPoint K M Unit (fun _ => t) ≫ inc)
    (hw : mapFieldPoints lT (towerPoints K M L G z) = emb w) :
    Units.map (algebraMap M L).toMonoidHom t.toMul = w.toMul := by
  apply Additive.ofMul.injective
  apply inj
  change _ = emb w
  rw [← hw]
  apply Additive.toMul.injective
  rw [he]
  change z.toMul ≫ lT = _ at hz
  change _ = (towerArrow K M L ≫ z.toMul) ≫ lT
  rw [Category.assoc,hz,← Category.assoc,poleTowerPoint]
#print axioms poleTowerUnit
end Q484.Height

