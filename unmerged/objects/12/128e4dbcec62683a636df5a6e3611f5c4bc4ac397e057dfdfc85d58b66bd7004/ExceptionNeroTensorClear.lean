import Mathlib
namespace Q484.Crystal
open scoped TensorProduct
theorem integral_tensor_clear {S : Type} [AddCommGroup S] (d : S ⊗[ℤ] ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ s : S, s ⊗ₜ[ℤ] (1 : ℚ) = n • d := by
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | tmul s q =>
    refine ⟨q.den, q.den_ne_zero, q.num • s, ?_⟩
    have hq : q.num • (1 : ℚ) = q.den • q := by
      rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, mul_comm]
      exact (Rat.mul_den_eq_num q).symm
    rw [TensorProduct.smul_tmul, hq]
    change TensorProduct.mk ℤ S ℚ s (q.den • q) =
      q.den • TensorProduct.mk ℤ S ℚ s q
    rw [map_nsmul]
  | add x y hx hy =>
    obtain ⟨n, hn, s, hs⟩ := hx
    obtain ⟨m, hm, r, hr⟩ := hy
    refine ⟨m * n, mul_ne_zero hm hn, m • s + n • r, ?_⟩
    let f := (TensorProduct.mk ℤ S ℚ).flip (1 : ℚ)
    change f s = n • x at hs
    change f r = m • y at hr
    change f (m • s + n • r) = _
    rw [map_add, map_nsmul, map_nsmul, hs, hr, smul_add, smul_smul, smul_smul,
      Nat.mul_comm n m]

#print axioms integral_tensor_clear
end Q484.Crystal
