import Q484.HeightFull.ActualBostSelectedBridge
import Q484.HeightFull.ActualBostPolarUniversal
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Curve Q484.Main Q484.JointCrystal Q484.Local Q484.AddSection Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (g₂ g₃ : K)
    [(markedShort g₂ g₃).IsElliptic] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e (markedShort g₂ g₃).a₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

variable {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "C₀" => (((markedShort g₂ g₃).baseChange F).baseChange ℂ).toProjective

theorem actualBostSelectedAtlas [DecidableEq ℂ] [(C₀).IsElliptic]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (origin : ActionJinOrigin jin)
    (formula : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple WC,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases (WC).a₄ P.val Q.val R.val)
    (iso : jin.X ≅ A.variety) (ih : IsMonHom iso.hom) (ii : IsMonHom iso.inv)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (he : e ≫ projection (Fin 3) K = A.variety.hom) (ha : IsAffineOpen V₀)
    (E : VectorExtension A) {X : Scheme.{0}} (π : X ⟶ A.variety.left)
    (total : E.total = Over.mk (π ≫ A.variety.hom)) (proj : HEq E.projection.left π)
    (compare : actualBostLineComparison E (AlgebraicClosure K))
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e (markedShort g₂ g₃).a₆) = 1)
    (i : 𝔸(Unit; (O₀).toScheme) ⟶ X) (j : 𝔸(Unit; (V₀).toScheme) ⟶ X)
    (hi₀ : IsPullback p₁ i (O₀).ι π)
    (hj : IsPullback p₂ j (V₀).ι π)
    (glue : picGeoGlueFirst O₀ V₀ ≫ i = second O₀ V₀ d ≫ j)

    (exp : ℂ →+ (C₀).toAffine.Point) (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b])
    {S : ℂ → ℂ} (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (aff : ∀ z ∉ (⟨a,b,hi⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨a,b,hi⟩ : PeriodPair).weierstrassP z)
        ((⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2) h)
    : ActualBostSelectedInput g₂ g₃ := by
  refine ⟨jin,origin,formula,A,iso,ih,ii,E,compare,?_⟩
  intro cmp
  exact actualBostPolarUniversal (A:=A) (F:=F) e (markedShort g₂ g₃) image rfl rfl rfl he ha
    E π total proj (AlgebraicClosure K) cmp d l r hl hr hd i j hi₀ hj glue
    exp a b u v hi diff one norm zeros first second kernel aff

#print axioms actualBostSelectedAtlas
end Q484.HeightFull

