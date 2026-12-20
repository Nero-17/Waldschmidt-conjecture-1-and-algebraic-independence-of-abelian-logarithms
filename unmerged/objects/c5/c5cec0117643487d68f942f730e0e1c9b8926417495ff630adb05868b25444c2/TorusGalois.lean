import Q484.HeightFull.TorusProduct
import Q484.HeightFull.TorusChange
import Q484.Geometry.Galois
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height.IntegralTorus

open Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem unitPoint_projection (K L J : Type) [CommRing K] [CommRing L] [Algebra K L]
    (z : J → Additive Lˣ) (j : J) :
    unitPoint K L J z ≫ torusProjection K J j = unitPoint K L Unit (fun _ => z j) := by
  let φ := torusPoint (K := K) (fun i => (z i).toMul)
  have h : φ.comp (coordinateMap K J j) = torusPoint (K := K) (fun _ : Unit => (z j).toMul) := by
    apply (torusRepresentable (K := K) («ι» := Unit) (L := L)).symm.injective
    funext i
    cases i
    apply Units.ext
    change torusPoint (K := K) (fun i => (z i).toMul)
      (coordinateMap K J j (torusVariable ((),true))) =
      torusPoint (K := K) (fun _ : Unit => (z j).toMul) (torusVariable ((),true))
    rw [coordinate_var, torusPoint_var, torusPoint_var]
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

theorem unitPoint_galois (K L J : Type) [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (z : J → Additive Lˣ) :
    galoisArrow σ ≫ unitPoint K L J z =
      unitPoint K L J (fun j => Additive.ofMul
        (Units.map σ.toRingEquiv.toRingHom.toMonoidHom (z j).toMul)) := by
  have h : σ.toAlgHom.comp (torusPoint (K := K) (fun i => (z i).toMul)) =
      torusPoint (K := K) (fun i => Units.map σ.toRingEquiv.toRingHom.toMonoidHom
        (z i).toMul) := by
    apply (torusRepresentable (K := K) («ι» := J) (L := L)).symm.injective
    funext i
    apply Units.ext
    change σ (torusPoint (K := K) (fun i => (z i).toMul) (torusVariable (i,true))) =
      torusPoint (K := K) (fun i => Units.map σ.toRingEquiv.toRingHom.toMonoidHom
        (z i).toMul) (torusVariable (i,true))
    rw [torusPoint_var, torusPoint_var]
    rfl
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

end Q484.Height.IntegralTorus
