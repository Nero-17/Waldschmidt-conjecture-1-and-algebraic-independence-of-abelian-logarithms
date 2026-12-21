import JMHeightChart
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)

theorem segreAbsolute_unique :
    ∃! r : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F),
      (∀ i j, σ (x (i,j) / x (a,b)) =
        pivotRatios e a z ha i * pivotRatios e b (-z) hb j) →
      Height.logHeight x / Module.finrank ℚ F = r := by
  obtain ⟨u,v,_,_,hs⟩ := segreHeight_sum_absolute e z a b ha hb
  refine ⟨u + v, hs a b ha hb, ?_⟩
  intro r hr
  obtain ⟨T,hT,w,hw,col,row,prod⟩ := segreChartField e z a b ha hb
  letI : NumberField T := hT
  have rep (i j : Fin n) : T.val (w (i,j) / w (a,b)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j := by
    rw [hw, div_one, prod i j, map_mul, col i, row j]
  exact (hr T T.val w rep).symm.trans (hs a b ha hb T T.val w rep)

theorem segreAbsolute_comparison {F : Type} [Field F] [NumberField F] [Algebra K F]
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F)
    (hx : ∀ i j, σ (x (i,j) / x (a,b)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (bound : |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C)
    (c d : Fin n)
    (hc : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    {G : Type} [Field G] [NumberField G] [Algebra K G]
    (τ : G →ₐ[K] AlgebraicClosure K) (y : Fin n × Fin n → G)
    (hy : ∀ i j, τ (y (i,j) / y (c,d)) =
      pivotRatios e c z hc i * pivotRatios e d (-z) hd j) :
    |Height.logHeight y / Module.finrank ℚ G - h z| ≤ C := by
  rw [← segreChartHeight_independent e z a b c d ha hb hc hd σ τ x y hx hy]
  exact bound

end Q484.AddChange
