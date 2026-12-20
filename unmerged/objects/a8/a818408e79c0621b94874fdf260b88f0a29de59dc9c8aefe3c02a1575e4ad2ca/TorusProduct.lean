import Q484.HeightFull.IntegralTorus
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height.IntegralTorus

open Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (O J : Type) [CommRing O]

def coordinateMap (j : J) : torusRing O Unit →ₐ[O] torusRing O J :=
  torusPoint (fun _ => torusCoordinates (AlgHom.id O (torusRing O J)) j)

theorem coordinate_var (j : J) (b : Bool) :
    coordinateMap O J j (torusVariable ((), b)) = torusVariable (j,b) := by
  unfold coordinateMap
  rw [torusPoint_var]
  cases b <;> rfl

def torusProjection (j : J) : schemeTorus O J ⟶ schemeTorus O Unit :=
  Over.homMk (Spec.map (CommRingCat.ofHom (coordinateMap O J j).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (coordinateMap O J j).commutes)))

theorem unitSections_projection (z : J → Additive Oˣ) (j : J) :
    unitSections O J z ≫ torusProjection O J j = unitSections O Unit (fun _ => z j) := by
  let φ := torusPoint (K := O) (fun i => (z i).toMul)
  have h : φ.comp (coordinateMap O J j) = torusPoint (K := O) (fun _ : Unit => (z j).toMul) := by
    apply (torusRepresentable (K := O) («ι» := Unit) (L := O)).symm.injective
    funext i
    cases i
    apply Units.ext
    change torusPoint (K := O) (fun i => (z i).toMul)
      (coordinateMap O J j (torusVariable ((),true))) =
      torusPoint (K := O) (fun _ : Unit => (z j).toMul) (torusVariable ((),true))
    rw [coordinate_var, torusPoint_var, torusPoint_var]
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

private def toRingMap {R : CommRingCat.{0}} {X : Scheme.{0}} (p : X ⟶ Spec R) :
    R ⟶ Γ(X, ⊤) := ((ΓSpec.adjunction.homEquiv X (op R)).symm p).unop

private theorem toRingMap_comp {R S : CommRingCat.{0}} {X : Scheme.{0}}
    (p : X ⟶ Spec R) (a : S ⟶ R) :
    toRingMap (p ≫ Spec.map a) = a ≫ toRingMap p := by
  unfold toRingMap
  exact congrArg Quiver.Hom.unop (ΓSpec.adjunction.homEquiv_naturality_right_symm p a.op)

private theorem toRingMap_injective {R : CommRingCat.{0}} {X : Scheme.{0}} :
    Function.Injective (toRingMap (X := X) (R := R)) := by
  intro x y h
  apply (ΓSpec.adjunction.homEquiv X (op R)).symm.injective
  exact congrArg Quiver.Hom.op h

variable (X : Over (Spec (.of O)))

private abbrev globalAlgebra : Algebra O Γ(X.left, ⊤) :=
  (toRingMap X.hom).hom.toAlgebra

private def pointMap (p : X ⟶ schemeTorus O J) :
    let _ := globalAlgebra O X
    torusRing O J →ₐ[O] Γ(X.left, ⊤) :=
  let _ := globalAlgebra O X
  { (toRingMap p.left).hom with
    commutes' := fun r => by
      have h := toRingMap_comp p.left (CommRingCat.ofHom (algebraMap O (torusRing O J)))
      have hw : p.left ≫ Spec.map (CommRingCat.ofHom (algebraMap O (torusRing O J))) = X.hom :=
        Over.w p
      rw [hw] at h
      exact ConcreteCategory.congr_hom h.symm r }

private def pointEquiv : (X ⟶ schemeTorus O J) ≃ (J → Γ(X.left, ⊤)ˣ) :=
  let _ := globalAlgebra O X
  (Equiv.ofBijective (pointMap O J X) (by
    constructor
    · intro p q h
      apply Over.OverMorphism.ext
      apply toRingMap_injective
      exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
    · intro a
      let p := (ΓSpec.adjunction.homEquiv X.left (op (.of (torusRing O J))))
        (CommRingCat.ofHom a.toRingHom).op
      have hp : toRingMap p = CommRingCat.ofHom a.toRingHom := by
        unfold toRingMap p
        rw [Equiv.symm_apply_apply]
        rfl
      have hw : p ≫ Spec.map (CommRingCat.ofHom (algebraMap O (torusRing O J))) = X.hom := by
        apply toRingMap_injective
        rw [toRingMap_comp, hp]
        exact CommRingCat.hom_ext (RingHom.ext a.commutes)
      exact ⟨Over.homMk p hw, AlgHom.ext fun r => ConcreteCategory.congr_hom hp r⟩)).trans
        torusRepresentable.symm

private theorem point_projection (p : X ⟶ schemeTorus O J) (j : J) :
    pointEquiv O Unit X (p ≫ torusProjection O J j) () = pointEquiv O J X p j := by
  apply Units.ext
  change toRingMap (p.left ≫ Spec.map (CommRingCat.ofHom (coordinateMap O J j).toRingHom))
    (torusVariable (K := O) ((),true)) = toRingMap p.left (torusVariable (K := O) (j,true))
  rw [toRingMap_comp]
  change toRingMap p.left (coordinateMap O J j (torusVariable ((),true))) = _
  rw [coordinate_var]

def torusFan : IsLimit (Fan.mk (f := fun _ : J => schemeTorus O Unit)
    (schemeTorus O J) (torusProjection O J)) := by
  refine Fan.IsLimit.mk _ (fun s => (pointEquiv O J s.pt).symm
    (fun j => pointEquiv O Unit s.pt (s.proj j) ())) ?_ ?_
  · intro s j
    apply (pointEquiv O Unit s.pt).injective
    funext u
    cases u
    change pointEquiv O Unit s.pt (_ ≫ torusProjection O J j) () = _
    rw [point_projection, Equiv.apply_symm_apply]
  · intro s m hm
    apply (pointEquiv O J s.pt).injective
    rw [Equiv.apply_symm_apply]
    funext j
    rw [← point_projection]
    exact congrArg (fun p => pointEquiv O Unit s.pt p ()) (hm j)

end Q484.Height.IntegralTorus
