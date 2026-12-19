import Q484.HeightFull.PicGeoRestrict
import Q484.HeightFull.PicGeoFamily
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

structure PicGeoLocal {S T X : Scheme} (p : X ⟶ S) (i : T ⟶ S) where
  coord : ∀ {D : Scheme} (f : D ⟶ T), PicGeoPt p (f ≫ i) ≃ Γ(D, ⊤)
  natural : ∀ {D D' : Scheme} {f : D ⟶ T} (k : D' ⟶ D) (g : PicGeoPt p (f ≫ i)),
    coord (k ≫ f) (picGeoRestrictPre p i f k g) = k.appTop (coord f g)

variable {S T X : Scheme} {p : X ⟶ S} {i : T ⟶ S}
noncomputable def picGeoLocalHom (A : PicGeoLocal p i) (P Q : PicGeoLine T) :
    PicGeoHom (pullback.snd p i) P Q where
  rep f := ((picGeoScale (P.b f) (Q.b f)).symm.trans (A.coord f).symm).trans
    (picGeoRestrict p i f)
  pull := by
    intro D D' f k g
    let z := (A.coord f).symm (Q.b f (g ((P.b f).symm 1)))
    change Q.b (k ≫ f) (picGeoScale (P.b (k ≫ f)) (Q.b (k ≫ f))
      (A.coord (k ≫ f) ((picGeoRestrict p i (k ≫ f)).symm
        (picGeoPre k (picGeoRestrict p i f z)))) ((P.b (k ≫ f)).symm 1)) = _
    rw [picGeoScale_eval, LinearEquiv.apply_symm_apply, ← picGeoRestrict_natural,
      Equiv.symm_apply_apply, A.natural]
    unfold z
    rw [Equiv.apply_symm_apply]

theorem picGeoLocalHom_fst (A : PicGeoLocal p i) (P Q : PicGeoLine T)
    {D : Scheme} (f : D ⟶ T) (u : P.M f →ₗ[Γ(D, ⊤)] Q.M f) :
    ((picGeoLocalHom A P Q).rep f u).val ≫ pullback.fst p i =
      ((A.coord f).symm (Q.b f (u ((P.b f).symm 1)))).val :=
  picGeoRestrict_fst p i f ((A.coord f).symm (Q.b f (u ((P.b f).symm 1))))

#print axioms picGeoLocalHom
#print axioms picGeoLocalHom_fst
end Q484.HeightFull
