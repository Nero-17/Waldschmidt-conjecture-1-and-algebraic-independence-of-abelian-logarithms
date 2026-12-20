import Q484.Mixed.SchemeTorus
open CategoryTheory AlgebraicGeometry Opposite
namespace Q484.JointCrystal.WindowTorus
open Q484.Mixed
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable (O J : Type) [Field O]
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

def pointEquiv : (X ⟶ schemeTorus O J) ≃ (J → Γ(X.left, ⊤)ˣ) :=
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

theorem natural {Y : Over (Spec (.of O))} (f : Y ⟶ X) (p : X ⟶ schemeTorus O J) (j : J) :
    pointEquiv O J Y (f ≫ p) j =
      Units.map f.left.appTop.hom.toMonoidHom (pointEquiv O J X p j) := by
  apply Units.ext
  change toRingMap (f.left ≫ p.left) (torusVariable (K := O) (j,true)) =
    f.left.appTop (toRingMap p.left (torusVariable (K := O) (j,true)))
  have h : toRingMap (f.left ≫ p.left) = toRingMap p.left ≫ f.left.appTop := by
    unfold toRingMap
    exact congrArg Quiver.Hom.unop (ΓSpec.adjunction.homEquiv_naturality_left_symm f.left p.left)
  rw [h]
  rfl

theorem affine (R : Type) [CommRing R] [Algebra O R] (x : J → Rˣ) (j : J) :
    pointEquiv O J (algebraSpec O R) (schemeTorusPoints O R J x) j =
      Units.map (toRingMap (𝟙 (Spec (.of R)))).hom.toMonoidHom (x j) := by
  apply Units.ext
  change toRingMap (Spec.map (CommRingCat.ofHom (torusPoint (K := O) x).toRingHom))
    (torusVariable (K := O) (j,true)) = toRingMap (𝟙 (Spec (.of R))) (x j : R)
  rw [← Category.id_comp (Spec.map _), toRingMap_comp]
  change toRingMap (𝟙 (Spec (.of R))) (torusPoint (K := O) x (torusVariable (j,true))) = _
  rw [torusPoint_var]
  rfl

#print axioms natural
end
end Q484.JointCrystal.WindowTorus

