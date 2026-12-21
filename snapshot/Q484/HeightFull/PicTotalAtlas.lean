import Q484.HeightFull.PicTotalAffine
import Q484.HeightFull.PicTotalZero
import Q484.HeightFull.PicGeoTripleLaws

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {S : Scheme.{0}}

/-- The projection and zero section use the very same chart inclusions. -/
theorem picTotalAtlas {J : Type} (U : J → S.Opens) (cover : ∀ y : S, ∃ i, y ∈ U i)
    (w : ∀ i j, Γ((U i ⊓ U j : S.Opens).toScheme, ⊤)ˣ)
    (law : ∀ i j k, PicGeoUnitTriple (U i) (U j) (U k) (w i j) (w i k) (w j k)) :
    ∃ (L : Over S) (zero : S ⟶ L.left) (inc : ∀ i, 𝔸(Unit; (U i).toScheme) ⟶ L.left),
      (∀ i, IsPullback (𝔸(Unit; (U i).toScheme) ↘ (U i).toScheme) (inc i) (U i).ι L.hom) ∧
      (∀ i, (U i).ι ≫ zero = homOfVector (𝟙 (U i).toScheme) (fun _ : Unit => 0) ≫ inc i) ∧
      (∀ i j, picGeoGlueSwap (U i) (U j) (w i j) ≫
        picGeoGlueFirst (U j) (U i) ≫ inc j = picGeoGlueFirst (U i) (U j) ≫ inc i) := by
  have hc : iSup U = ⊤ := by
    apply top_unique
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr (cover y)
  let D := (picGeoGlueData U w (picGeoTripleDiag U w law) (picGeoTripleInv U w law) law).glue
  obtain ⟨p,H⟩ := picTotalAffineSpace U w (picGeoTripleDiag U w law) (picGeoTripleInv U w law) law
  let inc : ∀ i, 𝔸(Unit; (U i).toScheme) ⟶ D.glued := fun i => D.ι i
  have h : ∀ i j, picGeoGlueSwap (U i) (U j) (w i j) ≫
      picGeoGlueFirst (U j) (U i) ≫ inc j = picGeoGlueFirst (U i) (U j) ≫ inc i :=
    fun i j => D.glue_condition i j
  obtain ⟨zero,hz⟩ := picTotalZero U hc w inc h
  exact ⟨Over.mk p,zero,inc,H,hz,h⟩

#print axioms picTotalAtlas
end
end Q484.HeightFull
