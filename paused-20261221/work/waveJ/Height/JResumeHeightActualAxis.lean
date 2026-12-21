import JHeightQuadratic
import JQHeightCover
import JResumeHeightSilverman
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

theorem resumeActualFromAxis {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (closed : IsClosedImmersion e) (proj : e ≫ projection (Fin n) K = A.variety.hom)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (law : ∀ x y, h (x + y) + h (x - y) = 2 * h x + 2 * h y)
    (bound : ∀ (z : A.pointsOver (AlgebraicClosure K)) (a : Fin n)
      (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
      (L : IntermediateField K (AlgebraicClosure K)) [NumberField L] (x : Fin n → L),
      x a = 1 → (∀ i, L.val (x i) = pivotRatios e a z ha i) →
      |affineHeight x - h z| ≤ C) :
    SilvermanGeometric A ∧ SymmetricHeight A := by
  have src : SilvermanGeometric A := by
    apply SilvermanGeometric.of_parallelogram n e closed proj h C law
    intro z
    obtain ⟨a,b,ha,hb,L,nL,w,hw,col,row,fac⟩ := segreChartFieldExists e z
    letI : NumberField L := nL
    refine ⟨a,ha,L,inferInstance,nL,inferInstance,L.val,(fun i => w (i,b)),?_,?_,?_⟩
    · exact hw.trans_ne one_ne_zero
    · intro i
      change L.val (w (i,b) / w (a,b)) = _
      rw [hw, div_one, col]
    · have hbound := bound z a ha L (fun i => w (i,b)) hw col
      rw [affineHeight_eq_of_one_coord (fun i => w (i,b)) a hw] at hbound
      exact hbound
  exact ⟨src, src.symmetric⟩
end Q484.AddChange

