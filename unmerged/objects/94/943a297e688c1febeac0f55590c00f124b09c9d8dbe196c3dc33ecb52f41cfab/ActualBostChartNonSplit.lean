import Q484.HeightFull.ActualBostPolynomialValues
import Q484.HeightFull.ActualBostPointChartValues
import Q484.HeightFull.ActualBostNoSection
import Q484.HeightFull.ActualBostPeriodInputs
import Q484.HeightFull.ActualBostSectionComplex
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b₆ : K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e b₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

theorem actualBostChartNonSplit [DecidableEq ℂ]
    (he : e ≫ projection (Fin 3) K = A.variety.hom) (ha : IsAffineOpen V₀)
    (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L] (compare : actualBostLineComparison E L)
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e b₆) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ E.total.left) (j : 𝔸(Unit; (V₀).toScheme) ⟶ E.total.left)
    (hi₀ : IsPullback p₁ i (O₀).ι E.projection.left)
    (hj : IsPullback p₂ j (V₀).ι E.projection.left)
    (glue : picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j)
    (W : WeierstrassCurve.Affine ℂ) [W.IsElliptic]
    (exp : ℂ →+ W.Point) (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b])
    {S : ℂ → ℂ} (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (aff : ∀ z ∉ (⟨a,b,hi⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨a,b,hi⟩ : PeriodPair).weierstrassP z)
        ((⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2) h)
    (path : ℂ → A.pointsOver ℂ)
    (mem : ∀ z, S z ≠ 0 → (path z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀)
    (coord : ∀ z hz, pivotRatios e 2 (path z) (mem z hz) =
      ![(⟨a,b,hi⟩ : PeriodPair).weierstrassP z,
        (⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2,1]) :
    E.universal ∧ E.degree = 1 := by
  apply actualBostTransferComplex E L compare
  rintro ⟨sec,hsec⟩
  let P : PeriodPair := ⟨a,b,hi⟩
  obtain ⟨D,m,n,x,y,h,disc,zeroes,period,leg,aff'⟩ :=
    actualBostPeriodInputs W exp a b u v hi diff one norm zeros first second kernel aff
  have points := actualBostPointChartValues e b₆ l r hl hr S P.weierstrassP
    P.derivWeierstrassP path mem coord
  have values := actualBostPolynomialValues A e he V₀ ha (actionPolarLe e b₆)
    (actionPolarDen e b₆) rfl l r hl hr (actionPolarParam e b₆) S P.weierstrassP
    P.derivWeierstrassP 0 (algebraMap K ℂ b₆) points
  exact actualBostNoSection (A:=A) E.projection.left O₀ V₀ d (actionPolarParam e b₆)
    l r hl hr hd i j hi₀ hj glue h disc P exp zeroes kernel period m n leg x y aff'
    0 (algebraMap K ℂ b₆) values sec.left
    (congrArg (fun t : actualArrowTest ℂ A.variety ⟶ A.variety => t.left) hsec)

#print axioms actualBostChartNonSplit
end Q484.HeightFull
