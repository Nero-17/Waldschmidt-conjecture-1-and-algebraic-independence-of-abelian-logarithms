import Q484.HeightFull.PicTotalChange
import Q484.Projection.VeroneseGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {S X : Scheme.{0}}

theorem picTotalZero {J : Type} (U : J → S.Opens) (cover : iSup U = ⊤)
    (w : ∀ i j, Γ((U i ⊓ U j : S.Opens).toScheme, ⊤)ˣ)
    (inc : ∀ i, 𝔸(Unit; (U i).toScheme) ⟶ X)
    (glue : ∀ i j, picGeoGlueSwap (U i) (U j) (w i j) ≫
      picGeoGlueFirst (U j) (U i) ≫ inc j = picGeoGlueFirst (U i) (U j) ≫ inc i) :
    ∃ zero : S ⟶ X, ∀ i, (U i).ι ≫ zero =
      homOfVector (𝟙 (U i).toScheme) (fun _ : Unit => 0) ≫ inc i := by
  apply Q484.Projection.Veronese.glue U cover
    (fun i => homOfVector (𝟙 (U i).toScheme) (fun _ : Unit => 0) ≫ inc i)
  intro i j T p q h
  have hr : Set.range (p ≫ (U i).ι) ⊆ Set.range (U i ⊓ U j : S.Opens).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    constructor
    · exact (p y).property
    · rw [h]
      exact (q y).property
  let x := IsOpenImmersion.lift (U i ⊓ U j : S.Opens).ι (p ≫ (U i).ι) hr
  have hx : x ≫ (U i ⊓ U j : S.Opens).ι = p ≫ (U i).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have g := picTotalChange (U i) (U j) (w i j) (inc i) (inc j) (glue i j)
    x p q hx (hx.trans h) 0
  rw [mul_zero] at g
  rw [← Category.assoc, ← Category.assoc q, picTotalZeroPre, picTotalZeroPre]
  exact g

#print axioms picTotalZero
end
end Q484.HeightFull
