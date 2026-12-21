import Q484.HeightFull.PicIdealComplement

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
variable {K : Type} [Field K] (C : AbelianVariety K) (L : Over C.variety.left)
    (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    {X Y : Scheme} (f : X ⟶ L.left) (hf : Set.range f ⊆ (Set.range zero)ᶜ)

noncomputable def picIdealLift (hf : Set.range f ⊆ (Set.range zero)ᶜ) :
    X ⟶ (picIdealTotal C L zero).left :=
  IsOpenImmersion.lift (picIdealInc C L zero).left f (by
    rw [picIdealComplement]
    exact hf)

@[reassoc]
theorem picIdealLift_fac :
    picIdealLift C L zero f hf ≫ (picIdealInc C L zero).left = f := by
  unfold picIdealLift
  exact IsOpenImmersion.lift_fac _ _ _

theorem picIdealLift_unique (g : X ⟶ (picIdealTotal C L zero).left)
    (hg : g ≫ (picIdealInc C L zero).left = f) :
    g = picIdealLift C L zero f hf := by
  apply (cancel_mono (picIdealInc C L zero).left).mp
  exact hg.trans (picIdealLift_fac C L zero f hf).symm

theorem picIdealLift_precomp (k : Y ⟶ X) :
    k ≫ picIdealLift C L zero f hf = picIdealLift C L zero (k ≫ f)
      (by rintro _ ⟨y,rfl⟩; exact hf ⟨k y,rfl⟩) := by
  apply picIdealLift_unique
  rw [Category.assoc,picIdealLift_fac]

#print axioms picIdealLift_precomp
end Q484.HeightFull
