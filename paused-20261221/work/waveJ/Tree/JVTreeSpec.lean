import JUTreeBaseChange
import Mathlib

namespace Q484.Curve
open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct
universe u

noncomputable def jvAffinePoints {k R L : Type u} [Field k] [CommRing R] [Field L]
    [Algebra k R] [Algebra k L] {X : Scheme.{u}}
    (e : X ≅ Spec (CommRingCat.of R)) (p : X ⟶ Spec (CommRingCat.of k))
    (hp : p = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    {f : Spec (CommRingCat.of L) ⟶ X //
      f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (R →ₐ[k] L) where
  toFun f := by
    let g := (Scheme.Spec.preimage (f.val ≫ e.hom)).unop
    have hg : Spec.map g = f.val ≫ e.hom := Scheme.Spec.map_preimage _
    have h : CommRingCat.ofHom (algebraMap k R) ≫ g =
        CommRingCat.ofHom (algebraMap k L) := by
      apply Quiver.Hom.op_inj
      apply Scheme.Spec.map_injective
      change Spec.map (_ ≫ g) = Spec.map _
      rw [Spec.map_comp, hg, Category.assoc, ← hp, f.property] <;> simp
    exact { g.hom with commutes' := fun x => congrArg (fun a => a.hom x) h }
  invFun g := by
    refine ⟨Spec.map (CommRingCat.ofHom g.toRingHom) ≫ e.inv, ?_⟩
    have h : CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom g.toRingHom =
        CommRingCat.ofHom (algebraMap k L) := by
      ext x
      exact g.commutes x
    rw [hp, Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, h]
  left_inv f := by
    apply Subtype.ext
    change Scheme.Spec.map (Scheme.Spec.preimage (f.val ≫ e.hom)) ≫ e.inv = f.val
    rw [Functor.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv g := by
    apply AlgHom.ext
    intro x
    change (Scheme.Spec.preimage ((Scheme.Spec.map (CommRingCat.ofHom g.toRingHom).op ≫
      e.inv) ≫ e.hom)).unop.hom x = g x
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.preimage_map]
    rfl

noncomputable def jvSpecPoints (k R L : Type u) [Field k] [CommRing R] [Field L]
    [Algebra k R] [Algebra k L] :
    {f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) //
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (R →ₐ[k] L) :=
  jvAffinePoints (R := R) (Iso.refl _) _ (Category.id_comp _).symm

noncomputable def jvSpecBaseChange (k R L : Type u) [Field k] [CommRing R] [Field L]
    [Algebra k R] [Algebra k L] :
    {f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R) //
      f ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) =
        Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (L ⊗[k] R →ₐ[L] L) :=
  (jvSpecPoints k R L).trans (tensor_geometric_points k L R).symm

end Q484.Curve

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry

noncomputable def jvGlobalPoints {k L : Type u} [Field k] [Field L] [Algebra k L]
    (X : Scheme.{u}) [IsAffine X] [Algebra k Γ(X, ⊤)]
    (p : X ⟶ Spec (CommRingCat.of k))
    (hp : p = X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, ⊤)))) :
    {f : Spec (CommRingCat.of L) ⟶ X //
      f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k L))} ≃ (Γ(X, ⊤) →ₐ[k] L) :=
  jvAffinePoints (R := Γ(X, ⊤)) X.isoSpec p hp

end Q484.Curve
