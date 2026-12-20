import Q484.HeightFull.PicIdealZero
import Q484.HeightFull.PicGeoIdeal
import Q484.HeightFull.PicGeoGlueNat

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    {e : C.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion e] {b : K}
local notation "A" => C.variety
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))

/-- Coordinates of a Hom from the second projection to the sum change by
the source frame ratio divided by the target frame ratio. -/
def picIdealFamilyRatio
    (r : ∀ i j : PicGeoIdeal e b, Γ((i.V ⊓ j.V : C.variety.left.Opens).toScheme, ⊤)ˣ)
    {Y : Scheme} (p : Y ⟶ (A ⨯ A).left) (i j k l : PicGeoIdeal e b)
    (s : Y ⟶ (i.V ⊓ j.V : C.variety.left.Opens).toScheme)
    (t : Y ⟶ (k.V ⊓ l.V : C.variety.left.Opens).toScheme)
    (_ : s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι = p ≫ (prod.snd : A ⨯ A ⟶ A).left)
    (_ : t ≫ (k.V ⊓ l.V : C.variety.left.Opens).ι = p ≫ (picIdealSum C).left) : Γ(Y, ⊤)ˣ :=
  picGeoGlueUnit s (r i j) / picGeoGlueUnit t (r k l)

theorem picIdealFamilySlice
    (r : ∀ i j : PicGeoIdeal e b, Γ((i.V ⊓ j.V : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (x : BK) (i j k l : PicGeoIdeal e b) {Y : Scheme} (p : Y ⟶ C.variety.left)
    (s : Y ⟶ (i.V ⊓ j.V : C.variety.left.Opens).toScheme)
    (t : Y ⟶ (k.V ⊓ l.V : C.variety.left.Opens).toScheme)
    (hs : s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι = p)
    (ht : t ≫ (k.V ⊓ l.V : C.variety.left.Opens).ι = p ≫ (pointTranslation x).left) :
    ∃ (h : s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι =
          (p ≫ (picIdealSlice C x).left) ≫ (prod.snd : A ⨯ A ⟶ A).left)
      (kt : t ≫ (k.V ⊓ l.V : C.variety.left.Opens).ι =
          (p ≫ (picIdealSlice C x).left) ≫ (picIdealSum C).left),
      picIdealFamilyRatio r (p ≫ (picIdealSlice C x).left)
        i j k l s t h kt =
        picGeoGlueUnit s (r i j) /
          picGeoGlueUnit t (r k l) := by
  have h : (picIdealSlice C x).left ≫ (prod.snd : A ⨯ A ⟶ A).left = 𝟙 C.variety.left :=
    congrArg (fun f => f.left) (picIdealSlice_snd C x)
  have hk : (picIdealSlice C x).left ≫ (picIdealSum C).left = (pointTranslation x).left :=
    congrArg (fun f => f.left) (picIdealSlice_sum C x)
  refine ⟨?_,?_,rfl⟩
  · rw [Category.assoc,h,Category.comp_id,hs]
  · rw [Category.assoc,hk,ht]

theorem picIdealFamilyOrigin
    (r : ∀ i j : PicGeoIdeal e b, Γ((i.V ⊓ j.V : C.variety.left.Opens).toScheme, ⊤)ˣ)
    (i j : PicGeoIdeal e b) {Y : Scheme}
    (s : Y ⟶ (i.V ⊓ j.V : C.variety.left.Opens).toScheme) :
    let p := (s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι) ≫ (picIdealSlice C 0).left
    ∃ (h : s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι = p ≫ (prod.snd : A ⨯ A ⟶ A).left)
      (k : s ≫ (i.V ⊓ j.V : C.variety.left.Opens).ι = p ≫ (picIdealSum C).left),
      picIdealFamilyRatio r p i j i j s s h k = 1 := by
  have hz : pointTranslation (0 : BK) = 𝟙 A := by
    unfold pointTranslation
    rw [map_zero, zero_add]
    rfl
  have h : (picIdealSlice C 0).left ≫ (prod.snd : A ⨯ A ⟶ A).left = 𝟙 C.variety.left :=
    congrArg (fun f => f.left) (picIdealSlice_snd C 0)
  have k : (picIdealSlice C 0).left ≫ (picIdealSum C).left = 𝟙 C.variety.left :=
    congrArg (fun f => f.left) ((picIdealSlice_sum C 0).trans hz)
  dsimp only
  refine ⟨?_,?_,by unfold picIdealFamilyRatio; simp⟩
  · rw [Category.assoc _ (picIdealSlice C 0).left,h,Category.comp_id]
  · rw [Category.assoc _ (picIdealSlice C 0).left,k,Category.comp_id]

#print axioms picIdealFamilyOrigin
#print axioms picIdealFamilySlice
end
end Q484.HeightFull

