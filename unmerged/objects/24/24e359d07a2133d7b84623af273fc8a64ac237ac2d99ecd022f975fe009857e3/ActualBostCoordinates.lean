import Q484.HeightFull.ActualBostSectionComplex
import Q484.HeightFull.ActualVectorAtlasSection

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  (E : VectorExtension A) (U V : A.variety.left.Opens)
local notation "I₀" => (U ⊓ V : A.variety.left.Opens)
local notation "β" => (fieldSpecMap K ℂ)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

def actualBostChart :
    pullback (U.ι ≫ A.variety.hom) β ⟶ pullback A.variety.hom β :=
  pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

theorem actualBostCoordinates (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ E.total.left) (j : 𝔸(Unit; V.toScheme) ⟶ E.total.left)
    (hi : IsPullback p₁ i U.ι E.projection.left)
    (hj : IsPullback p₂ j V.ι E.projection.left)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (h : actualBostSection E ℂ) :
    ∃ (z : Γ(pullback (U.ι ≫ A.variety.hom) β,⊤))
      (w : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∀ {T : Scheme.{0}} (a : T ⟶ pullback (U.ι ≫ A.variety.hom) β)
        (b : T ⟶ pullback (V.ι ≫ A.variety.hom) β) (x : T ⟶ (I₀).toScheme),
        x ≫ (I₀).ι = (a ≫ pullback.fst _ _) ≫ U.ι →
        x ≫ (I₀).ι = (b ≫ pullback.fst _ _) ≫ V.ι →
        a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ →
        b.appTop w = a.appTop z + x.appTop d := by
  obtain ⟨s,hs⟩ := h
  have he : s.left ≫ E.projection.left = pullback.fst A.variety.hom β :=
    congrArg (fun t : actualArrowTest ℂ A.variety ⟶ A.variety => t.left) hs
  have hr (W : A.variety.left.Opens) :
      pullback.fst (W.ι ≫ A.variety.hom) β ≫ W.ι =
        (actualBostChart (A := A) W ≫ s.left) ≫ E.projection.left := by
    rw [Category.assoc, he, actualBostChart, pullback.lift_fst]
  obtain ⟨z,w,hw⟩ := sectionCoordinates U V d E.projection.left i j hi hj glue
    _ _ _ _ (hr U) (hr V)
  refine ⟨z,w,?_⟩
  intro T a b x ha hb hab
  apply hw a b x ha hb
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (fun t => t ≫ s.left)
  apply pullback.hom_ext
  · simp only [Category.assoc, actualBostChart, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans ((ha.symm.trans hb).trans (Category.assoc _ _ _))
  · simpa only [Category.assoc, actualBostChart, pullback.lift_snd] using hab

#print axioms actualBostCoordinates
end
end Q484.HeightFull
