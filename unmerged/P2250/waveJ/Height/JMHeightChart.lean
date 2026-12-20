import JLHeightProduct
import JLHeightChart
import JKHeightChart

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem segreHeight_sum_absolute {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b) :
    ∃ u v : ℝ,
      (∀ (j : Fin n) (hj : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K j)
        (F : Type) [Field F] [NumberField F] [Algebra K F]
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
        (∀ i, σ (x i) = pivotRatios e j z hj i) → Height.logHeight x / Module.finrank ℚ F = u) ∧
      (∀ (j : Fin n) (hj : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K j)
        (F : Type) [Field F] [NumberField F] [Algebra K F]
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
        (∀ i, σ (x i) = pivotRatios e j (-z) hj i) → Height.logHeight x / Module.finrank ℚ F = v) ∧
      ∀ (c d : Fin n)
        (hc : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
        (hd : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
        (F : Type) [Field F] [NumberField F] [Algebra K F]
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n × Fin n → F),
        (∀ i j, σ (x (i,j) / x (c,d)) = pivotRatios e c z hc i * pivotRatios e d (-z) hd j) →
        Height.logHeight x / Module.finrank ℚ F = u + v := by
  obtain ⟨u,hu,_⟩ := absoluteChartHeight_unique e z a ha
  obtain ⟨v,hv,_⟩ := absoluteChartHeight_unique e (-z) b hb
  refine ⟨u,v,hu,hv,?_⟩
  intro c d hc hd F _ _ _ σ x hx
  obtain ⟨T,hT,w,hw,col,row,_⟩ := segreChartField e z a b ha hb
  letI : NumberField T := hT
  let p := fun i : Fin n => w (i,b)
  let q := fun j : Fin n => w (a,j)
  have hp : p a = 1 := hw
  have hq : q b = 1 := hw
  have hprod (i j : Fin n) :
      T.val ((p i * q j) / (p a * q b)) = pivotRatios e a z ha i * pivotRatios e b (-z) hb j := by
    rw [hp, hq, one_mul, div_one, map_mul]
    exact congrArg₂ (· * ·) (col i) (row j)
  have eq := segreChartHeight_independent e z c d a b hc hd ha hb σ T.val x
    (fun t => p t.1 * q t.2) hx hprod
  rw [eq, logHeight_product_pivots p q a b (hp ▸ one_ne_zero) (hq ▸ one_ne_zero),
    add_div, hu a ha T T.val p col, hv b hb T T.val q row]

end Q484.AddChange
