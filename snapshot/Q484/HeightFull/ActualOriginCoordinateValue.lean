import Q484.HeightFull.ActualOriginCoordinatePoint
import Q484.HeightFull.ActualOriginCoordinatePoly

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry MvPolynomial
open Q484.Projection.ProjectiveChart Q484.Local
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actualOriginCoordinateValue {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (h : Γ((vectorOpen A (e ⁻¹ᵁ U K 1)).left,⊤))
    (V : A.variety.left.Opens) (ha : IsAffineOpen V) (hv : V ≤ e ⁻¹ᵁ U K 1)
    (eq : V = (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen h))
    (g : Γ(pullback (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤)) :
    let O := e ⁻¹ᵁ U K 1
    let f := (vectorOpenLE A hv).left.appTop
    ∃ P : MvPolynomial (Fin 3) ℂ,
      ∀ (p : Spec (.of ℂ) ⟶ V.toScheme)
        (hp : p ≫ V.ι ≫ A.variety.hom = fieldSpecMap K ℂ),
      let s := picGeoComplexRing (p.appTop (f (-O.topIso.inv (hyperplaneEq e 1 0))))
      let w := picGeoComplexRing (p.appTop (f (-O.topIso.inv (hyperplaneEq e 1 2))))
      let H := picGeoComplexRing (p.appTop (f h))
      picGeoComplexRing ((actualBostPointLift (A:=A) V p hp).appTop g) =
        aeval ![s,w,H⁻¹] P := by
  intro O f
  obtain ⟨k,hk,poly⟩ := actualOriginCoordinatePoly A e he h V ha hv eq
  obtain ⟨P,hP⟩ := poly g
  refine ⟨P,?_⟩
  intro p hp
  let s := f (-O.topIso.inv (hyperplaneEq e 1 0))
  let w := f (-O.topIso.inv (hyperplaneEq e 1 2))
  let a := pullback.fst (V.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)
  have hi : picGeoComplexRing (p.appTop k) = (picGeoComplexRing (p.appTop (f h)))⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul,← map_mul,hk,map_one,map_one]
  have e₁ : (fun i => a.appTop (![s,w,k] i)) = ![a.appTop s,a.appTop w,a.appTop k] := by
    funext i
    fin_cases i <;> rfl
  have e₂ : (fun i => picGeoComplexRing (p.appTop (![s,w,k] i))) =
      ![picGeoComplexRing (p.appTop s),picGeoComplexRing (p.appTop w),
        (picGeoComplexRing (p.appTop (f h)))⁻¹] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hi
  have result := actualOriginCoordinatePoint (A:=A) V p hp ![s,w,k] P
  dsimp only at result
  rw [e₁,e₂,hP] at result
  exact result

#print axioms actualOriginCoordinateValue
end Q484.HeightFull
