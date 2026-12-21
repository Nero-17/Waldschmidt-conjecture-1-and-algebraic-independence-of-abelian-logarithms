import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem quadratic_eq_of_uniform_bound {G : Type*} [AddCommGroup G]
    (h g : G → ℝ) (C : ℝ)
    (qh : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (qg : ∀ (m : ℕ) z, g (m • z) = (m : ℝ)^2 * g z)
    (bound : ∀ z, |h z - g z| ≤ C) : h = g := by
  funext z
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m, hm⟩ := exists_nat_gt (C / |h z - g z| + 1)
  have hc : 0 ≤ C := (abs_nonneg _).trans (bound z)
  have hm1 : (1 : ℝ) ≤ m := by
    have := div_nonneg hc pos.le
    linarith
  have big : C < (m : ℝ)^2 * |h z - g z| := by
    apply (div_lt_iff₀ pos).mp
    nlinarith
  have small := bound (m • z)
  rw [qh, qg, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (m : ℝ))] at small
  exact big.not_ge small

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}

def silvermanWitnessBound (e : A.variety.left ⟶ space (Fin n) K)
    (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ) : Prop :=
  ∀ z : A.pointsOver (AlgebraicClosure K), ∃ (b : Fin n)
    (hz : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra K F)
    (σ : F →ₐ[K] AlgebraicClosure K) (x : Fin n → F),
    x b ≠ 0 ∧ (∀ i, σ (x i / x b) = pivotRatios e b z hz i) ∧
    |Height.logHeight x / Module.finrank ℚ F - h z| ≤ C

theorem silvermanWitness_unique (e : A.variety.left ⟶ space (Fin n) K)
    (h g : A.pointsOver (AlgebraicClosure K) → ℝ) (C D : ℝ)
    (qh : ∀ (m : ℕ) z, h (m • z) = (m : ℝ)^2 * h z)
    (qg : ∀ (m : ℕ) z, g (m • z) = (m : ℝ)^2 * g z)
    (bh : silvermanWitnessBound (A := A) e h C)
    (bg : silvermanWitnessBound (A := A) e g D) : h = g := by
  apply quadratic_eq_of_uniform_bound h g (C+D) qh qg
  intro z
  obtain ⟨a,ha,F,fF,nF,kF,σ,x,hx,rx,bx⟩ := bh z
  obtain ⟨b,hb,L,fL,nL,kL,τ,y,hy,ry,by'⟩ := bg z
  have xb : x b ≠ 0 := by
    intro hzero
    have hh := rx b
    rw [hzero, zero_div, map_zero] at hh
    exact pivotRatios_ne_zero e a b z ha hb hh.symm
  have equal := affineHeight_common_field σ τ (fun i => x i / x b)
      (fun i => y i / y b) (by
    intro i
    rw [ry]
    apply mul_left_cancel₀ (pivotRatios_ne_zero e a b z ha hb)
    rw [pivotRatios_change e a b z ha hb i, ← rx b, ← rx i, ← map_mul]
    congr 1
    field_simp)
  have nx : (fun i => x i / x b) = (x b)⁻¹ • x := by
    funext i
    change x i / x b = (x b)⁻¹ * x i
    rw [div_eq_mul_inv, mul_comm]
  have ny : (fun i => y i / y b) = (y b)⁻¹ • y := by
    funext i
    change y i / y b = (y b)⁻¹ * y i
    rw [div_eq_mul_inv, mul_comm]
  rw [affineHeight_eq_of_one_coord (fun i => x i / x b) b (div_self xb),
      affineHeight_eq_of_one_coord (fun i => y i / y b) b (div_self hy), nx, ny,
      Height.logHeight_smul_eq_logHeight x (inv_ne_zero xb),
      Height.logHeight_smul_eq_logHeight y (inv_ne_zero hy)] at equal
  rw [equal] at bx
  rw [abs_le] at bx by' ⊢
  constructor <;> linarith

#print axioms silvermanWitness_unique
end Q484.AddChange
