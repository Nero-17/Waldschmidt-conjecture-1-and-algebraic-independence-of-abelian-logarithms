import Q484.HeightFull.TorusGalois
import Q484.HeightFull.LineKernel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open IntegralTorus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {S B : Over (Spec (.of K))} [GrpObj S] [GrpObj B]
    (f : S ⟶ B) (e : schemeTorus K Unit ≅ pullback f (1 : Over.mk (𝟙 _) ⟶ B))

def actionKernelIncl : schemeTorus K Unit ⟶ S :=
  e.hom ≫ pullback.fst _ _

theorem actionKernel_pullback :
    IsPullback (actionKernelIncl f e) (lineBase _) f 1 := by
  refine IsPullback.of_iso_pullback ⟨?_⟩ e rfl (lineBase_unique _ _)
  rw [actionKernelIncl, Category.assoc, pullback.condition, ← Category.assoc, lineBase_unique
    (e.hom ≫ pullback.snd _ _) (lineBase _)]

def actionKernelUnit (K : Type) [Field K] (i : Bool) : Additive (torusRing K Bool)ˣ :=
  Additive.ofMul (torusCoordinates (AlgHom.id K (torusRing K Bool)) i)

/-- Multiplicativity of the rigidification on the universal pair of units.
This is an equality of morphisms out of the two-dimensional torus. -/
def actionKernelLaw : Prop :=
  unitPoint K (torusRing K Bool) Unit
    (fun _ => actionKernelUnit K true + actionKernelUnit K false) ≫ actionKernelIncl f e =
  (unitPoint K (torusRing K Bool) Unit (fun _ => actionKernelUnit K true) ≫ actionKernelIncl f e) *
  (unitPoint K (torusRing K Bool) Unit (fun _ => actionKernelUnit K false) ≫ actionKernelIncl f e)

variable {L : Type} [CommRing L] [Algebra K L]

private theorem actionKernel_natural (z : Bool → Additive Lˣ)
    (x : Additive (torusRing K Bool)ˣ) :
    unitPoint K L Bool z ≫ unitPoint K (torusRing K Bool) Unit (fun _ => x) =
      unitPoint K L Unit (fun _ => Additive.ofMul (Units.map
        (torusPoint (K := K) (fun i => (z i).toMul)).toMonoidHom x.toMul)) := by
  let φ := torusPoint (K := K) (fun i => (z i).toMul)
  have h : φ.comp (torusPoint (K := K) (fun _ : Unit => x.toMul)) =
      torusPoint (K := K) (fun _ : Unit => Units.map φ.toMonoidHom x.toMul) := by
    apply (torusRepresentable (K := K) («ι» := Unit) (L := L)).symm.injective
    funext i
    apply Units.ext
    change φ (torusPoint (K := K) (fun _ : Unit => x.toMul) (torusVariable (i,true))) =
      torusPoint (K := K) (fun _ : Unit => Units.map φ.toMonoidHom x.toMul) (torusVariable (i,true))
    rw [torusPoint_var, torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

theorem actionKernel_mul (law : actionKernelLaw f e) (a b : Additive Lˣ) :
    unitPoint K L Unit (fun _ => a+b) ≫ actionKernelIncl f e =
      (unitPoint K L Unit (fun _ => a) ≫ actionKernelIncl f e) *
      (unitPoint K L Unit (fun _ => b) ≫ actionKernelIncl f e) := by
  let z : Bool → Additive Lˣ := fun t => if t then a else b
  have hz (i : Bool) : Units.map (torusPoint (K := K) (fun t => (z t).toMul)).toMonoidHom
      (actionKernelUnit K i).toMul = (z i).toMul := by
    apply Units.ext
    exact torusPoint_var (K := K) (fun t => (z t).toMul) (i,true)
  unfold actionKernelLaw at law
  have h := congrArg (fun p => unitPoint K L Bool z ≫ p) law
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      actionKernel_natural,actionKernel_natural,actionKernel_natural] at h
  have hadd (x y : Additive (torusRing K Bool)ˣ) : (x+y).toMul = x.toMul * y.toMul := rfl
  simp only [hadd,map_mul,hz] at h
  exact h

#print axioms actionKernel_pullback
#print axioms actionKernel_mul
end Q484.Height


