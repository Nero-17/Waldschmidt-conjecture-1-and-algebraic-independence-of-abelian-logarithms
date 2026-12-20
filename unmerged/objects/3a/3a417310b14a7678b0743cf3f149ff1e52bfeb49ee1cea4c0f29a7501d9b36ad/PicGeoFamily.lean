import Q484.HeightFull.PicGeoScale
import Q484.HeightFull.PicGeoRep
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
variable {S Y : Scheme} {π : Y ⟶ S}

structure PicGeoLine (S : Scheme) where
  M : ∀ {D : Scheme}, (D ⟶ S) → Type
  [add : ∀ {D : Scheme} (f : D ⟶ S), AddCommGroup (M f)]
  [modu : ∀ {D : Scheme} (f : D ⟶ S), Module Γ(D, ⊤) (M f)]
  b : ∀ {D : Scheme} (f : D ⟶ S), M f ≃ₗ[Γ(D, ⊤)] Γ(D, ⊤)
attribute [instance] PicGeoLine.add PicGeoLine.modu

structure PicGeoHom (π : Y ⟶ S) (P Q : PicGeoLine S) where
  rep : ∀ {D : Scheme} (f : D ⟶ S), (P.M f →ₗ[Γ(D, ⊤)] Q.M f) ≃ PicGeoPt π f
  pull : ∀ {D D' : Scheme} {f : D ⟶ S} (k : D' ⟶ D)
      (g : P.M f →ₗ[Γ(D, ⊤)] Q.M f),
    let g' := (rep (k ≫ f)).symm (picGeoPre k (rep f g))
    Q.b _ (g' ((P.b _).symm 1)) = k.appTop (Q.b f (g ((P.b f).symm 1)))

variable {P Q : PicGeoLine S}
noncomputable def picGeoNatHom (R : PicGeoHom π P Q) :
    PicGeoNat (𝔸(Unit; S) ↘ S) π where
  ev f := ((picGeoAffine f).trans (picGeoScale (P.b f) (Q.b f))).trans (R.rep f)
  natural := by
    intro D D' f k g
    let u := picGeoScale (P.b f) (Q.b f) (picGeoAffine f g)
    refine congrArg Subtype.val (a₂ := picGeoPre k (R.rep f u)) (a₁ := R.rep (k ≫ f) (picGeoScale (P.b _) (Q.b _) (picGeoAffine _ (picGeoPre k g)))) ?_
    apply (R.rep (k ≫ f)).symm.injective

    rw [Equiv.symm_apply_apply]
    apply (picGeoScale (P.b (k ≫ f)) (Q.b (k ≫ f))).symm.injective
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ (R.pull k u).symm
    dsimp [u]
    rw [picGeoScale_eval,LinearEquiv.apply_symm_apply]
    change (k ≫ g.val).appTop _ = k.appTop (g.val.appTop _)
    rw [Scheme.Hom.comp_appTop]
    rfl
#print axioms picGeoNatHom
end Q484.HeightFull

