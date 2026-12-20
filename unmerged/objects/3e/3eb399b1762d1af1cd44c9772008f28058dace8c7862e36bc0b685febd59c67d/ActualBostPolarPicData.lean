import Q484.HeightFull.ActualBostPolarUniversal
import Q484.HeightFull.ActualBostTransfer
import Q484.HeightFull.RankStopActualBostPeriod
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas Q484.Crystal Q484.AddChange Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option quotPrecheck false
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (W : WeierstrassCurve.Affine K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen e W.a₆)
local notation "I₀" => (O₀ ⊓ V₀ : A.variety.left.Opens)
local notation "p₁" => (𝔸(Unit; (O₀).toScheme) ↘ (O₀).toScheme)
local notation "p₂" => (𝔸(Unit; (V₀).toScheme) ↘ (V₀).toScheme)

variable {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem actualBostPolarSameCurve [DecidableEq ℂ] [(C₀).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (he : e ≫ projection (Fin 3) K = A.variety.hom) (ha : IsAffineOpen V₀)
    (E : VectorExtension A) {X : Scheme.{0}} (π : X ⟶ A.variety.left)
    (total : E.total = Over.mk (π ≫ A.variety.hom)) (proj : HEq E.projection.left π)
    (L : Type) [Field L] [Algebra K L]
    [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (d : Γ((I₀).toScheme,⊤))
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V₀).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V₀).ι = (I₀).ι)
    (hd : d * r.appTop (actionPolarParam e W.a₆) = 1)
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
    : actualBostLineComparison E L → E.universal ∧ E.degree = 1 := by
  intro compare
  exact actualBostPolarUniversal (A:=A) (F:=F) e W image h₁ h₂ h₃ he ha E π total proj L
    compare d l r hl hr hd i j hi₀ hj glue exp a b u v hi diff one norm zeros first second kernel aff

#print axioms actualBostPolarSameCurve
end Q484.HeightFull

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Main
open Q484.Projection.ProjectiveChart Q484.Local Q484.HeightGrid Q484.Height
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]

theorem actualBostPolarPicData
    (plane : ∀ h : (markedShort g₂ g₃).IsElliptic, letI := h
      PicMilnePlane g₂ g₃)
    (short : ∀ h : (markedShort g₂ g₃).IsElliptic, letI := h
      ∀ [GrpObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [IsCommMonObj (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)]
      [Smooth (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom]
      [GeometricallyConnected (vectorCubic (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆).hom],
      let A := vectorCubicAbelianClassical (markedShort g₂ g₃).a₄
        (markedShort g₂ g₃).a₆ (vectorCubicConnected _ _)
      ∃ E : VectorExtension A, actualBostLineComparison E L ∧
        (actualBostLineComparison E L → E.universal ∧ E.degree = 1)) :
    PicBostData g₂ g₃ := by
  intro h
  letI := h
  refine ⟨plane h,actualBostTransferCurve g₂ g₃ ?_⟩
  intro group comm smooth connected
  obtain ⟨E,cmp,universal⟩ := @short h group comm smooth connected
  exact ⟨E,universal cmp⟩

#print axioms actualBostPolarPicData
end Q484.HeightFull

