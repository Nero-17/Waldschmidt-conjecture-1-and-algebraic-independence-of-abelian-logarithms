import JTTreeKernel

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Z]

theorem period_half_mem (q : V →+ Z)
    (h : ∀ z : Z, (2 : ℕ) • z = 0 → z = 0)
    {x : V} (hx : x ∈ q.ker) : (2 : ℚ)⁻¹ • x ∈ q.ker := by
  change q x = 0 at hx
  change q ((2 : ℚ)⁻¹ • x) = 0
  apply h
  rw [← map_nsmul, two_nsmul, ← two_smul ℚ, smul_smul,
    mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul, hx]

theorem period_dyadic_mem (q : V →+ Z)
    (h : ∀ z : Z, (2 : ℕ) • z = 0 → z = 0)
    {x : V} (hx : x ∈ q.ker) (n : ℕ) :
    ((2 : ℚ)⁻¹ ^ n) • x ∈ q.ker := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact period_half_mem q h ih

theorem period_dyadic_nonzero {x : V} (hx : x ≠ 0) (n : ℕ) :
    ((2 : ℚ)⁻¹ ^ n) • x ≠ 0 := by
  intro h
  have hn : ((2 : ℚ)⁻¹ ^ n) ≠ 0 := by positivity
  have he := congrArg (fun t : V => ((2 : ℚ)⁻¹ ^ n)⁻¹ • t) h
  exact hx (by simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul, smul_zero] using he)

end Q484.Curve
