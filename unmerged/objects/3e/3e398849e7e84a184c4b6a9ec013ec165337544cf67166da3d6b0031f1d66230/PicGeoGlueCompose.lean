import Q484.HeightFull.PicGeoGlueSwap
import Q484.HeightFull.PicGeoGlueTriple
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {S D : Scheme}

theorem picGeoFirstBase (U V : S.Opens) (a : D ⟶ 𝔸(Unit; (U ⊓ V : S.Opens).toScheme)) :
    (a ≫ picGeoGlueFirst U V) ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι =
    a ≫ (𝔸(Unit; (U ⊓ V : S.Opens).toScheme) ↘ (U ⊓ V : S.Opens).toScheme) ≫
      (U ⊓ V : S.Opens).ι := by
  unfold picGeoGlueFirst
  rw [Category.assoc, ← Category.assoc (AffineSpace.map _ _),
    (isPullback_map (n := Unit) _).w, Category.assoc _ (S.homOfLE _), Scheme.homOfLE_ι]

theorem picGeoFirstCoord (U V : S.Opens) (a : D ⟶ 𝔸(Unit; (U ⊓ V : S.Opens).toScheme)) :
    (a ≫ picGeoGlueFirst U V).appTop (coord U.toScheme ()) =
      a.appTop (coord (U ⊓ V : S.Opens).toScheme ()) := by
  unfold picGeoGlueFirst
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord]

theorem picGeoFirstExt (U : S.Opens) (a b : D ⟶ 𝔸(Unit; U.toScheme))
    (he : a ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι =
      b ≫ (𝔸(Unit; U.toScheme) ↘ U.toScheme) ≫ U.ι)
    (hc : a.appTop (coord U.toScheme ()) = b.appTop (coord U.toScheme ())) : a = b := by
  apply AffineSpace.hom_ext
  · rw [← cancel_mono U.ι, Category.assoc, Category.assoc]
    exact he
  · intro i
    cases i
    exact hc

def PicGeoUnitTriple (U V W : S.Opens)
    (u : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (v : Γ((U ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (w : Γ((V ⊓ W : S.Opens).toScheme, ⊤)ˣ) : Prop :=
  ∀ {T : Scheme} (x : T ⟶ (U ⊓ V : S.Opens).toScheme)
    (y : T ⟶ (U ⊓ W : S.Opens).toScheme) (z : T ⟶ (V ⊓ W : S.Opens).toScheme),
    x ≫ (U ⊓ V : S.Opens).ι = y ≫ (U ⊓ W : S.Opens).ι →
    z ≫ (V ⊓ W : S.Opens).ι = x ≫ (U ⊓ V : S.Opens).ι →
    z.appTop w.val * x.appTop u.val = y.appTop v.val

theorem picGeoGlueCompose (U V W : S.Opens)
    (u : Γ((U ⊓ V : S.Opens).toScheme, ⊤)ˣ)
    (v : Γ((U ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (w : Γ((V ⊓ W : S.Opens).toScheme, ⊤)ˣ)
    (law : PicGeoUnitTriple U V W u v w)
    (a : D ⟶ 𝔸(Unit; (U ⊓ V : S.Opens).toScheme))
    (b : D ⟶ 𝔸(Unit; (U ⊓ W : S.Opens).toScheme))
    (h : a ≫ picGeoGlueFirst U V = b ≫ picGeoGlueFirst U W) :
    ∃ c : D ⟶ 𝔸(Unit; (V ⊓ W : S.Opens).toScheme),
      c ≫ picGeoGlueFirst V W = a ≫ picGeoGlueSwap U V u ≫ picGeoGlueFirst V U ∧
      c ≫ picGeoGlueSwap V W w ≫ picGeoGlueFirst W V =
        b ≫ picGeoGlueSwap U W v ≫ picGeoGlueFirst W U := by
  let x := a ≫ (𝔸(Unit; (U ⊓ V : S.Opens).toScheme) ↘ (U ⊓ V : S.Opens).toScheme)
  let y := b ≫ (𝔸(Unit; (U ⊓ W : S.Opens).toScheme) ↘ (U ⊓ W : S.Opens).toScheme)
  have e : x ≫ (U ⊓ V : S.Opens).ι = y ≫ (U ⊓ W : S.Opens).ι := by
    unfold x y
    rw [Category.assoc, Category.assoc, ← picGeoFirstBase, ← picGeoFirstBase U W, h]
  have d : a.appTop (coord (U ⊓ V : S.Opens).toScheme ()) =
      b.appTop (coord (U ⊓ W : S.Opens).toScheme ()) := by
    rw [← picGeoFirstCoord, ← picGeoFirstCoord U W, h]
  have hr : Set.range (x ≫ (U ⊓ V : S.Opens).ι) ⊆ Set.range (V ⊓ W : S.Opens).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨q,rfl⟩
    constructor
    · exact (x q).property.2
    · rw [e]
      exact (y q).property.2
  let z := IsOpenImmersion.lift (V ⊓ W : S.Opens).ι (x ≫ (U ⊓ V : S.Opens).ι) hr
  have hz : z ≫ (V ⊓ W : S.Opens).ι = x ≫ (U ⊓ V : S.Opens).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have l := law x y z e hz
  let c := homOfVector z (fun _ : Unit => x.appTop u.val * a.appTop (coord (U ⊓ V : S.Opens).toScheme ()))
  refine ⟨c, ?_, ?_⟩
  · rw [← Category.assoc]
    apply picGeoFirstExt
    · rw [picGeoFirstBase, picGeoFirstBase, picGeoGlueSwap_base, ← Category.assoc c]
      unfold c
      rw [homOfVector_over, hz]
      exact Category.assoc _ _ _
    · rw [picGeoFirstCoord, picGeoFirstCoord, picGeoGlueSwap_coord]
      unfold c
      rw [homOfVector_appTop_coord]
      <;> rfl
  · rw [← Category.assoc, ← Category.assoc b]
    apply picGeoFirstExt
    · rw [picGeoFirstBase, picGeoFirstBase, picGeoGlueSwap_base, picGeoGlueSwap_base,
        ← Category.assoc c]
      unfold c
      rw [homOfVector_over, hz, e]
      exact Category.assoc _ _ _
    · rw [picGeoFirstCoord, picGeoFirstCoord, picGeoGlueSwap_coord, picGeoGlueSwap_coord]
      unfold c
      rw [homOfVector_over, homOfVector_appTop_coord, ← mul_assoc, l, d]
      <;> rfl

#print axioms picGeoGlueCompose
end
end Q484.HeightFull
