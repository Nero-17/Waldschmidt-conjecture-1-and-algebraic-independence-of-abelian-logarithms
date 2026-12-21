import JQHeightAbsolute
import JQHeightCover
import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

theorem SilvermanGeometric.resumeSameField {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (a b : Fin n)
          (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
          (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
          (L : IntermediateField K (AlgebraicClosure K)) (_ : NumberField L)
          (x y : Fin n → L),
          x a = 1 ∧ y b = 1 ∧
          (∀ i, L.val (x i) = pivotRatios e a z ha i) ∧
          (∀ j, L.val (y j) = pivotRatios e b (-z) hb j) ∧
          |affineHeight x + affineHeight y - (h z + h (-z))| ≤ 2 * C := by
  obtain ⟨n,e,closed,proj,h,C,q,bound⟩ := src
  refine ⟨n,e,closed,proj,h,C,q,?_⟩
  intro z
  obtain ⟨a,b,ha,hb,L,nL,w,hw,col,row,fac⟩ := segreChartFieldExists e z
  letI : NumberField L := nL
  have estimate := silverman_segre_all_representatives e h C q bound z a b ha hb
    L.val w (fun i j => by rw [hw, div_one, fac i j, map_mul, col, row])
  refine ⟨a,b,ha,hb,L,nL,(fun i => w (i,b)),(fun j => w (a,j)),hw,hw,col,row,?_⟩
  have prod : (fun t : Fin n × Fin n => w (t.1,b) * w (a,t.2)) = w := by
    funext t
    exact (fac t.1 t.2).symm
  rw [← affineHeight_product_pivots (fun i => w (i,b)) (fun j => w (a,j)) a b hw hw,
    prod, affineHeight_eq_of_one_coord w (a,b) hw]
  exact estimate

end Q484.AddChange
