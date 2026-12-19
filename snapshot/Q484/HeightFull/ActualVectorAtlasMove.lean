import Q484.HeightFull.PicGeoGlueNat

namespace Q484.HeightFull.ActualVectorAtlas
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S D : Scheme.{0}}

def addCoord (f : D ⟶ S) (d : Γ(S,⊤)) :=
  ((picGeoAffine f).trans (Equiv.addRight (f.appTop d))).trans (picGeoAffine f).symm

theorem addCoord_apply (f : D ⟶ S) (d : Γ(S,⊤)) (g) :
    picGeoAffine f (addCoord f d g) = picGeoAffine f g + f.appTop d := by
  simp only [addCoord,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def moveNat (d : Γ(S,⊤)) :
    PicGeoNat (𝔸(Unit; S) ↘ S) (𝔸(Unit; S) ↘ S) where
  ev f := addCoord f d
  natural := by
    intro D D' f k g
    refine congrArg Subtype.val (a₂ := picGeoPre k (addCoord f d g))
      (a₁ := addCoord (k ≫ f) d (picGeoPre k g)) ?_
    apply (picGeoAffine (k ≫ f)).injective
    rw [addCoord_apply,picGeoGluePre,picGeoGluePre,addCoord_apply,map_add,
      Scheme.Hom.comp_appTop]
    rfl

theorem moveIso (d : Γ(S,⊤)) :
    ∃ t : 𝔸(Unit; S) ≅ 𝔸(Unit; S), t.hom ≫ (𝔸(Unit; S) ↘ S) = (𝔸(Unit; S) ↘ S) ∧
      ∀ {D : Scheme} {f : D ⟶ S} (g : PicGeoPt (𝔸(Unit; S) ↘ S) f),
        g.val ≫ t.hom = (addCoord f d g).val :=
  picGeoIso (moveNat d)

def move (d : Γ(S,⊤)) := (moveIso d).choose

theorem move_coord (d : Γ(S,⊤)) (a : D ⟶ 𝔸(Unit; S)) :
    (a ≫ (move d).hom).appTop (coord S ()) =
      a.appTop (coord S ()) + (a ≫ (𝔸(Unit; S) ↘ S)).appTop d := by
  let f := a ≫ (𝔸(Unit; S) ↘ S)
  let g : PicGeoPt (𝔸(Unit; S) ↘ S) f := ⟨a,rfl⟩
  change (g.val ≫ (moveIso d).choose.hom).appTop (coord S ()) = _
  rw [(moveIso d).choose_spec.2 g]
  exact addCoord_apply f d g

#print axioms move_coord
end
end Q484.HeightFull.ActualVectorAtlas
