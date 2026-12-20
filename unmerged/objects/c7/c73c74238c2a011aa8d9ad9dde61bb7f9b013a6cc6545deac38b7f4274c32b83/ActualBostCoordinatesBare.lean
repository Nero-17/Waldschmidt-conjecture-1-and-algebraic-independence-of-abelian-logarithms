import Q484.HeightFull.ActualArrowDescendBase
import Q484.HeightFull.ActualVectorAtlasSection

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Scheme.{0}} (π : X ⟶ A.variety.left) (U V : A.variety.left.Opens)
local notation "I₀" => (U ⊓ V : A.variety.left.Opens)
local notation "β" => (fieldSpecMap K ℂ)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

def actualBareChart :
    pullback (U.ι ≫ A.variety.hom) β ⟶ pullback A.variety.hom β :=
  pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.snd _ _)
    (by rw [Category.assoc, pullback.condition])

theorem actualBareCoordinates (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback p₁ i U.ι π)
    (hj : IsPullback p₂ j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (s : pullback A.variety.hom β ⟶ X) (he : s ≫ π = pullback.fst A.variety.hom β) :
    ∃ (z : Γ(pullback (U.ι ≫ A.variety.hom) β,⊤))
      (w : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∀ {T : Scheme.{0}} (a : T ⟶ pullback (U.ι ≫ A.variety.hom) β)
        (b : T ⟶ pullback (V.ι ≫ A.variety.hom) β) (x : T ⟶ (I₀).toScheme),
        x ≫ (I₀).ι = (a ≫ pullback.fst _ _) ≫ U.ι →
        x ≫ (I₀).ι = (b ≫ pullback.fst _ _) ≫ V.ι →
        a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _ →
        b.appTop w = a.appTop z + x.appTop d := by
  have hr (W : A.variety.left.Opens) :
      pullback.fst (W.ι ≫ A.variety.hom) β ≫ W.ι =
        (actualBareChart (A := A) W ≫ s) ≫ π := by
    rw [Category.assoc, he, actualBareChart, pullback.lift_fst]
  obtain ⟨z,w,hw⟩ := sectionCoordinates U V d π i j hi hj glue
    _ _ _ _ (hr U) (hr V)
  refine ⟨z,w,?_⟩
  intro T a b x ha hb hab
  apply hw a b x ha hb
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (fun t => t ≫ s)
  apply pullback.hom_ext
  · simp only [Category.assoc, actualBareChart, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans ((ha.symm.trans hb).trans (Category.assoc _ _ _))
  · simpa only [Category.assoc, actualBareChart, pullback.lift_snd] using hab

theorem actualBareComplexPoints (d : Γ((I₀).toScheme,⊤))
    (c : Γ(V.toScheme,⊤)) (r : (I₀).toScheme ⟶ V.toScheme)
    (hd : d * r.appTop c = 1)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback p₁ i U.ι π)
    (hj : IsPullback p₂ j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (s : pullback A.variety.hom β ⟶ X) (he : s ≫ π = pullback.fst A.variety.hom β) :
    ∃ (z : Γ(pullback (U.ι ≫ A.variety.hom) β,⊤))
      (w : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∀ (a : Spec (.of ℂ) ⟶ pullback (U.ι ≫ A.variety.hom) β)
        (b : Spec (.of ℂ) ⟶ pullback (V.ι ≫ A.variety.hom) β)
        (x : Spec (.of ℂ) ⟶ (I₀).toScheme),
        x ≫ (I₀).ι = (a ≫ pullback.fst _ _) ≫ U.ι →
        x ≫ (I₀).ι = (b ≫ pullback.fst _ _) ≫ V.ι →
        a ≫ pullback.snd _ _ = 𝟙 _ → b ≫ pullback.snd _ _ = 𝟙 _ →
        (b.appTop w - a.appTop z) * x.appTop (r.appTop c) = 1 := by
  obtain ⟨z,w,hw⟩ := actualBareCoordinates (A := A) π U V d i j hi hj glue s he
  refine ⟨z,w,?_⟩
  intro a b x ha hb ha' hb'
  rw [hw a b x ha hb (ha'.trans hb'.symm), add_sub_cancel_left, ← map_mul, hd, map_one]

#print axioms actualBareCoordinates
#print axioms actualBareComplexPoints
end
end Q484.HeightFull
