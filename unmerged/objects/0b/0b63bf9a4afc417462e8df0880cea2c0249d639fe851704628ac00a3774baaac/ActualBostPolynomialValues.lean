import Q484.HeightFull.ActualAffineCoordinatePoint
import Q484.HeightFull.ActualOriginCoordinateValue
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.AddChange Q484.AddSection Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
variable {K : Type} [Field K] [Algebra K ℂ] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (V : A.variety.left.Opens) (ha : IsAffineOpen V) (hv : V ≤ e ⁻¹ᵁ U K 1)
    (H : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left,⊤))
    (eq : V = (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen H))
set_option quotPrecheck false
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "O₁" => (e ⁻¹ᵁ U K 1)
local notation "I₀" => (O₀ ⊓ V : A.variety.left.Opens)
local notation "β" => (fieldSpecMap K ℂ)
local notation "R₀" => (vectorOpenLE A hv).left.appTop

include he ha eq in
theorem actualBostPolynomialValues
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ V.toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ V.ι = (I₀).ι)
    (c : Γ(V.toScheme,⊤)) (S X₀ Y : ℂ → ℂ) (a₄ a₆ : ℂ)
    (points :      ∀ z, S z ≠ 0 → Y z ≠ 0 →
        let s := -2 * X₀ z / Y z
        let t := -2 / Y z
        1-a₄*s*t-a₆*t^2 ≠ 0 →
        ∃ (p : Spec (.of ℂ) ⟶ (I₀).toScheme) (hp : p ≫ (I₀).ι ≫ A.variety.hom = β),
          ∃ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀),
          (p ≫ l) ≫ (O₀).ι = y.toMul.left ∧
          pivotRatios e 2 y hy = ![X₀ z,Y z / 2,1] ∧
          picGeoComplexRing ((p ≫ r).appTop (R₀ (-(O₁).topIso.inv (hyperplaneEq e 1 0)))) = s ∧
          picGeoComplexRing ((p ≫ r).appTop (R₀ (-(O₁).topIso.inv (hyperplaneEq e 1 2)))) = t ∧
          picGeoComplexRing ((p ≫ r).appTop (R₀ H)) = 1-a₄*s*t-a₆*t^2 ∧
          picGeoComplexRing (p.appTop (r.appTop c)) = s) : ∀ (f : Γ(pullback ((O₀).ι ≫ A.variety.hom) β,⊤))
        (g₀ : Γ(pullback (V.ι ≫ A.variety.hom) β,⊤)),
      ∃ (P : MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 3) ℂ),
      ∀ z, S z ≠ 0 → Y z ≠ 0 →
        let s := -2 * X₀ z / Y z
        let t := -2 / Y z
        1-a₄*s*t-a₆*t^2 ≠ 0 →
        ∃ (p : Spec (.of ℂ) ⟶ (I₀).toScheme) (hp : p ≫ (I₀).ι ≫ A.variety.hom = β),
          let pa := actualBostPointLift (A := A) O₀ (p ≫ l)
            (by rw [Category.assoc, ← Category.assoc l, hl]; exact hp)
          let pb := actualBostPointLift (A := A) V (p ≫ r)
            (by rw [Category.assoc, ← Category.assoc r, hr]; exact hp)
          picGeoComplexRing (pa.appTop f) = MvPolynomial.aeval ![X₀ z,Y z / 2] P ∧
          picGeoComplexRing (pb.appTop g₀) = MvPolynomial.aeval ![s,t,(1-a₄*s*t-a₆*t^2)⁻¹] Q ∧
          picGeoComplexRing (p.appTop (r.appTop c)) = s := by
  intro f g₀
  obtain ⟨P,hP⟩ := actualAffineCoordinatePoint A e he f
  obtain ⟨Q,hQ⟩ := actualOriginCoordinateValue A e he H V ha hv eq g₀
  refine ⟨P,Q,?_⟩
  intro z hz hy s t hn
  obtain ⟨p,hp,y,hm,py,hxy,hs,ht,hh,hc⟩ := points z hz hy hn
  refine ⟨p,hp,?_⟩
  intro pa pb
  refine ⟨?_,?_,hc⟩
  · have h := hP (p ≫ l) (by rw [Category.assoc, ← Category.assoc l, hl]; exact hp) y hm py
    rw [hxy] at h
    exact h
  · have h := hQ (p ≫ r) (by rw [Category.assoc, ← Category.assoc r, hr]; exact hp)
    dsimp only at h
    rw [hs,ht,hh] at h
    exact h

#print axioms actualBostPolynomialValues
end Q484.HeightFull


