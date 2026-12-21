import Q484.HeightGeometricSymmetric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K]

theorem geometricHeight_embedding_independent {A : AbelianVariety K}
    {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (comparison : ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b),
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          (∀ i, σ (x i) = pivotRatios e b z hz i) →
          |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C)
    {F : Type} [Field F] [NumberField F] [Algebra K F]
    (σ τ : F →ₐ[K] AlgebraicClosure K) (y : A.pointsOver F) :
    h (heightGeometricPoint A σ y) = h (heightGeometricPoint A τ y) := by
  have bound (ρ : F →ₐ[K] AlgebraicClosure K) (p : A.pointsOver F) (a : Fin n)
      (ha : p.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K a) :
      |affineHeight (pivotRatios e a p ha) - h (heightGeometricPoint A ρ p)| ≤ C := by
    let z := heightGeometricPoint A ρ p
    obtain ⟨b,hz,B⟩ := comparison z
    have hb : p.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K b := by
      rw [← heightGeometricPoint_left A ρ p]
      exact hz
    have hx := B F ρ (pivotRatios e b p hb) (fun i =>
      (pivotRatios_map e b ρ p z rfl hb hz i).symm)
    have eq := affineHeight_eq_of_smul (pivotRatios e b p hb) (pivotRatios e a p ha)
      b a (pivotRatios_diag e b p hb) (pivotRatios_diag e a p ha)
      (pivotRatios e a p ha b) (pivotRatios_ne_zero e a b p ha hb)
      (fun i => (pivotRatios_change e a b p ha hb i).symm)
    rw [← eq, affineHeight_eq_of_one_coord _ b (pivotRatios_diag e b p hb)]
    exact hx
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / |h (heightGeometricPoint A σ y) -
    h (heightGeometricPoint A τ y)| + 1)
  obtain ⟨a, ha, _⟩ := comparison (heightGeometricPoint A σ (m • y))
  rw [heightGeometricPoint_left] at ha
  have hs := bound σ (m • y) a ha
  have ht := bound τ (m • y) a ha
  rw [map_nsmul, quad, abs_le] at hs ht
  have hu : (m : ℝ)^2 * |h (heightGeometricPoint A σ y) -
      h (heightGeometricPoint A τ y)| ≤ 2 * C := by
    rw [← abs_of_nonneg (sq_nonneg (m : ℝ)), ← abs_mul, abs_le, mul_sub]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hl : 2 * C / |h (heightGeometricPoint A σ y) -
      h (heightGeometricPoint A τ y)| < (m : ℝ)^2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 1 / 2)]
  exact (not_lt_of_ge hu) ((div_lt_iff₀ hd).mp hl)

end Q484.AddChange
