import Q484.HeightFull.ActualVectorAtlasMove

namespace Q484.HeightFull.ActualVectorAtlas
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
variable {S D : Scheme.{0}} (f : D ⟶ S)

def act (z : Γ(D,⊤)) :=
  ((picGeoAffine f).trans (Equiv.addRight z)).trans (picGeoAffine f).symm

theorem act_apply (z : Γ(D,⊤)) (g) :
    picGeoAffine f (act f z g) = picGeoAffine f g + z := by
  simp only [act,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem act_zero (g) : act f 0 g = g := by
  apply (picGeoAffine f).injective
  rw [act_apply,add_zero]

theorem act_add (z w : Γ(D,⊤)) (g) : act f (z+w) g = act f w (act f z g) := by
  apply (picGeoAffine f).injective
  rw [act_apply,act_apply,act_apply,add_assoc]

theorem act_unique (g h : PicGeoPt (𝔸(Unit; S) ↘ S) f) :
    ∃! z : Γ(D,⊤), act f z g = h := by
  refine ⟨picGeoAffine f h - picGeoAffine f g,?_,?_⟩
  · apply (picGeoAffine f).injective
    rw [act_apply]
    abel
  · intro z hz
    rw [← hz,act_apply]
    abel

theorem act_pull {D' : Scheme.{0}} (k : D' ⟶ D) (z : Γ(D,⊤))
    (g : PicGeoPt (𝔸(Unit; S) ↘ S) f) :
    picGeoPre k (act f z g) = act (k ≫ f) (k.appTop z) (picGeoPre k g) := by
  apply (picGeoAffine (k ≫ f)).injective
  rw [picGeoGluePre,act_apply,act_apply,picGeoGluePre,map_add]

theorem act_move (d : Γ(S,⊤)) (z : Γ(D,⊤)) (g : PicGeoPt (𝔸(Unit; S) ↘ S) f) :
    (act f z g).val ≫ (move d).hom = (act f z (addCoord f d g)).val := by
  change (act f z g).val ≫ (moveIso d).choose.hom = _
  rw [(moveIso d).choose_spec.2 (act f z g)]
  apply congrArg Subtype.val
  apply (picGeoAffine f).injective
  rw [addCoord_apply,act_apply,act_apply,addCoord_apply,add_right_comm]

#print axioms act_move
#print axioms act_pull
#print axioms act_unique
end
end Q484.HeightFull.ActualVectorAtlas
