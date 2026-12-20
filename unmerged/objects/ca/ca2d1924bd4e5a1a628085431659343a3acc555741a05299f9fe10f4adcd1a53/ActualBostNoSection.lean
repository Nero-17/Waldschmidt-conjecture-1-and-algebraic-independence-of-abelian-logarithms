import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.ActualPolarNoPolynomial
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Scheme.{0}} (π : X ⟶ A.variety.left) (U V : A.variety.left.Opens)
local notation "I₀" => (U ⊓ V : A.variety.left.Opens)
local notation "β" => (fieldSpecMap K ℂ)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

open Q484.Height Q484.HeightGrid Q484.Crystal
theorem actualBostNoSection (d : Γ((I₀).toScheme,⊤))
    (c : Γ(V.toScheme,⊤)) (l : (I₀).toScheme ⟶ U.toScheme)
    (r : (I₀).toScheme ⟶ V.toScheme)
    (hl : l ≫ U.ι = (I₀).ι) (hr : r ≫ V.ι = (I₀).ι)
    (hd : d * r.appTop c = 1)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback p₁ i U.ι π) (hj : IsPullback p₂ j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    {B : Type} [AddCommGroup B] {S X₀ Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ η) (disc : SlopeDisc S g X₀ Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ B) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (period : ∀ z, z ∈ L.lattice ↔ ∃ v, Λ v = z)
    (a b : ℤ × ℤ) (leg : Λ a * η b ≠ Λ b * η a)
    (x y : B → ℂ) (aff : ∀ z, S z ≠ 0 → x (u z) = X₀ z ∧ y (u z) = Y z / 2)
    (a₄ a₆ : ℂ)
    (values : ∀ (f : Γ(pullback (U.ι ≫ A.variety.hom) β,⊤))
        (g₀ : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∃ (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ),
      ∀ z, S z ≠ 0 → Y z ≠ 0 →
        let s := -2 * X₀ z / Y z
        let t := -2 / Y z
        1-a₄*s*t-a₆*t^2 ≠ 0 →
        ∃ (p : Spec (.of ℂ) ⟶ (I₀).toScheme) (hp : p ≫ (I₀).ι ≫ A.variety.hom = β),
          let pa := actualBostPointLift (A := A) U (p ≫ l)
            (by rw [Category.assoc, ← Category.assoc l, hl]; exact hp)
          let pb := actualBostPointLift (A := A) V (p ≫ r)
            (by rw [Category.assoc, ← Category.assoc r, hr]; exact hp)
          picGeoComplexRing (pa.appTop f) = MvPolynomial.aeval ![X₀ z,Y z / 2] P ∧
          picGeoComplexRing (pb.appTop g₀) = MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q ∧
          picGeoComplexRing (p.appTop (r.appTop c)) = s)
    (sec : pullback A.variety.hom β ⟶ X) (he : sec ≫ π = pullback.fst A.variety.hom β) :
    False := by
  obtain ⟨f,g₀,eq⟩ := actualBostPointValue (A := A) π U V d c l r hl hr hd i j hi hj glue sec he
  obtain ⟨P,Q,ev⟩ := values f g₀
  refine actualPolarNoPolynomial h disc L u zeroes lat period a b leg x y aff P Q a₄ a₆ ?_
  intro z hz hy s t hn
  obtain ⟨p,hp,hv⟩ := ev z hz hy hn
  have e := eq p hp
  dsimp only at e hv
  rw [hv.1,hv.2.1,hv.2.2] at e
  exact e

#print axioms actualBostNoSection
end
end Q484.HeightFull
