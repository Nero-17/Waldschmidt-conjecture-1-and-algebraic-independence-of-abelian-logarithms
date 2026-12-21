import JKHeightDivision
import JKHeightSegre
import JLHeightProduct

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem normalizedPivotHeight {K F G I : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Field G] [NumberField G] [Fintype I]
    [Algebra K F] [Algebra K G] (σ : F →ₐ[K] AlgebraicClosure K)
    (τ : G →ₐ[K] AlgebraicClosure K) (x : I → F) (y : I → G) (a : I)
    (hx : x a ≠ 0) (he : ∀ i, σ (x i / x a) = τ (y i)) :
    affineHeight y = Height.logHeight x / Module.finrank ℚ F := by
  let u := fun i => x i / x a
  have hu : u a = 1 := div_self hx
  have eq : u = (x a)⁻¹ • x := by
    funext i
    change x i / x a = (x a)⁻¹ * x i
    rw [div_eq_mul_inv, mul_comm]
  rw [← affineHeight_common_field σ τ u y he, affineHeight_eq_of_one_coord u a hu,
    eq, Height.logHeight_smul_eq_logHeight x (inv_ne_zero hx)]

theorem SilvermanGeometric.segreDivisionUpper {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (src : SilvermanGeometric A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) K = A.variety.hom ∧
      ∃ (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ),
        (∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z) ∧
        ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (a b : Fin n)
          (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
          (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
          (L : IntermediateField K (AlgebraicClosure K)) (_ : NumberField L)
          (w : Fin n × Fin n → L), w (a,b) = 1 ∧
          (∀ i j, L.val (w (i,j)) =
            pivotRatios e a z ha i * pivotRatios e b (-z) hb j) ∧
          ∀ P T : A.pointsOver (AlgebraicClosure K), ∀ d m : ℕ,
            d ≠ 0 → m ≠ 0 → m • T = 0 → d • z = P + T →
            Height.logHeight w / Module.finrank ℚ L ≤
              (h P + h (-P)) / (d : ℝ)^2 + 2*C := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src.division_upper
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro z
  obtain ⟨a,ha,F,fF,nF,kF,σ,x,hx,rx,_,bx⟩ := comparison z
  obtain ⟨b,hb,G,fG,nG,kG,τ,y,hy,ry,_,by'⟩ := comparison (-z)
  obtain ⟨L,nL,w,hw,col,row,mul⟩ := segreChartField e z a b ha hb
  refine ⟨a,b,ha,hb,L,nL,w,hw,?_,?_⟩
  · intro i j
    rw [mul i j, map_mul, col, row]
  intro P T d m hd hm ht he
  have negT : m • (-T) = 0 := by rw [smul_neg, ht, neg_zero]
  have negZ : d • (-z) = -P + -T := by
    rw [smul_neg, he]
    abel
  have left := bx P T d m hd hm ht he
  have right := by' (-P) (-T) d m hd hm negT negZ
  let u := fun i => w (i,b)
  let v := fun j => w (a,j)
  have eu := normalizedPivotHeight σ L.val x u a hx (fun i => (rx i).trans (col i).symm)
  have ev := normalizedPivotHeight τ L.val y v b hy (fun j => (ry j).trans (row j).symm)
  have ew : w = fun p : Fin n × Fin n => u p.1 * v p.2 := by
    funext p
    exact mul p.1 p.2
  rw [← affineHeight_eq_of_one_coord w (a,b) hw, ew,
    affineHeight_product_pivots u v a b hw hw, eu, ev, add_div]
  linarith

end Q484.AddChange
