import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange

theorem height_nonneg_of_uniform_lower_bound {G : Type*} [AddCommGroup G]
    (h : G → ℝ) (C : ℝ) (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (lower : ∀ z, -C ≤ h z) (z : G) : 0 ≤ h z := by
  by_contra! hz
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (-h z))
  have hlt := (div_lt_iff₀ (neg_pos.mpr hz)).mp hm
  have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)^2 := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hb := lower ((m + 1) • z)
  rw [quad] at hb
  linarith only [hb, hlt, mul_le_mul_of_nonneg_right hle (neg_pos.mpr hz).le]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem SilvermanGeometric.height_nonneg {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (n : ℕ) (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (comparison : ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
        (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
        (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
        x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b z hz i) ∧
        |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C) :
    ∀ z, 0 ≤ h z := by
  apply height_nonneg_of_uniform_lower_bound h C quad
  intro z
  obtain ⟨b,hz,F,fieldF,nfF,algF,σ,x,hb,hx,bound⟩ := comparison z
  have hn : 0 ≤ Height.logHeight x := by
    first | exact Height.logHeight_nonneg x | exact Height.logHeight_nonneg | positivity
  have hp : 0 ≤ Height.logHeight x / Module.finrank ℚ F :=
    div_nonneg hn (Nat.cast_nonneg _)
  linarith only [hp, (abs_le.mp bound).2]

#print axioms SilvermanGeometric.height_nonneg
end Q484.AddChange
