import Q484.HeightFull.ActualBostCoordinatesBare
import Q484.HeightFull.PicGeoFiber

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

def actualBostPointLift (p : Spec (.of ℂ) ⟶ U.toScheme)
    (hp : p ≫ U.ι ≫ A.variety.hom = β) :
    Spec (.of ℂ) ⟶ pullback (U.ι ≫ A.variety.hom) β :=
  pullback.lift p (𝟙 _) (by rw [Category.id_comp]; exact hp)

theorem actualBostPointValue (d : Γ((I₀).toScheme,⊤))
    (c : Γ(V.toScheme,⊤)) (l : (I₀).toScheme ⟶ U.toScheme)
    (r : (I₀).toScheme ⟶ V.toScheme)
    (hl : l ≫ U.ι = (I₀).ι) (hr : r ≫ V.ι = (I₀).ι)
    (hd : d * r.appTop c = 1)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback p₁ i U.ι π) (hj : IsPullback p₂ j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (s : pullback A.variety.hom β ⟶ X) (he : s ≫ π = pullback.fst A.variety.hom β) :
    ∃ (z : Γ(pullback (U.ι ≫ A.variety.hom) β,⊤))
      (w : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∀ (p : Spec (.of ℂ) ⟶ (I₀).toScheme) (hp : p ≫ (I₀).ι ≫ A.variety.hom = β),
        let a := actualBostPointLift (A := A) U (p ≫ l)
          (by rw [Category.assoc, ← Category.assoc l, hl]; exact hp)
        let b := actualBostPointLift (A := A) V (p ≫ r)
          (by rw [Category.assoc, ← Category.assoc r, hr]; exact hp)
        (picGeoComplexRing (b.appTop w) - picGeoComplexRing (a.appTop z)) *
          picGeoComplexRing (p.appTop (r.appTop c)) = 1 := by
  obtain ⟨z,w,h⟩ := actualBareComplexPoints (A := A) π U V d c r hd i j hi hj glue s he
  refine ⟨z,w,?_⟩
  intro p hp a b
  have hab := h a b p
    (by rw [show a ≫ pullback.fst _ _ = p ≫ l from pullback.lift_fst _ _ _,
      Category.assoc, hl])
    (by rw [show b ≫ pullback.fst _ _ = p ≫ r from pullback.lift_fst _ _ _,
      Category.assoc, hr])
    (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  rw [← map_sub, ← map_mul, hab, map_one]

#print axioms actualBostPointValue
end
end Q484.HeightFull
