import JHeightField
import Q484.HeightGeometricSymmetric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K]

theorem geometricHeight_galois {A : AbelianVariety K}
    {n : ℕ} (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (quad : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (comparison : ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
        (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b),
        ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
          (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
          (∀ i, σ (x i) = pivotRatios e b z hz i) →
          |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C)
    (ρ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)
    (y : A.pointsOver (AlgebraicClosure K)) :
    h (heightGeometricPoint A ρ y) = h y := by
  by_contra hn
  have hd := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * C / |h (heightGeometricPoint A ρ y) - h y| + 1)
  let p := m • y
  let z := heightGeometricPoint A ρ p
  obtain ⟨b,hb,B⟩ := comparison p
  obtain ⟨a,ha,D⟩ := comparison z
  have hp : p.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a := by
    rw [← heightGeometricPoint_left A ρ p]
    exact ha
  obtain ⟨T, hT, x, hx⟩ := heightCoordinatesField (pivotRatios e b p hb)
  letI : NumberField T := hT
  have hxa : x a ≠ 0 := by
    intro he
    have hzero := hx a
    rw [he, map_zero] at hzero
    exact pivotRatios_ne_zero e b a p hb hp hzero.symm
  have ht := B T T.val x hx
  have hs := D T (ρ.comp T.val) ((x a)⁻¹ • x) (by
    intro i
    rw [pivotRatios_map e a ρ p z rfl hp ha i, AlgHom.comp_apply]
    apply congrArg ρ
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hx, hx,
      ← pivotRatios_change e b a p hb hp i, ← mul_assoc,
      inv_mul_cancel₀ (pivotRatios_ne_zero e b a p hb hp), one_mul])
  rw [Height.logHeight_smul_eq_logHeight x (inv_ne_zero hxa)] at hs
  dsimp only [z, p] at hs ht
  rw [map_nsmul, quad, abs_le] at hs
  rw [quad, abs_le] at ht
  have hu : (m : ℝ)^2 * |h (heightGeometricPoint A ρ y) -
      h y| ≤ 2 * C := by
    rw [← abs_of_nonneg (sq_nonneg (m : ℝ)), ← abs_mul, abs_le, mul_sub]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hl : 2 * C / |h (heightGeometricPoint A ρ y) -
      h y| < (m : ℝ)^2 := by
    nlinarith [sq_nonneg ((m : ℝ) - 1 / 2)]
  exact (not_lt_of_ge hu) ((div_lt_iff₀ hd).mp hl)

end Q484.AddChange

