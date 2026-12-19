import Q484.Crystal.ExceptionNeroQuatNorm

namespace Q484.Crystal.NeroFirstCopy

theorem quatInjective {D R : Type} [Ring D] [Algebra ℚ D] [Ring R] [Nontrivial R]
    (w j : D) (hw : w^2 = -3) (hj : j^2 = -1) (ha : j*w = -(w*j))
    (basis : ∀ x : D, ∃ a b c d : ℚ, x = a • (1:D)+b • w+c • j+d • (w*j))
    (p : Dᵐᵒᵖ →+* R) : Function.Injective p := by
  apply (injective_iff_map_eq_zero p).mpr
  intro x hx
  obtain ⟨a,b,c,d,e⟩ := basis x.unop
  let n : ℚ := a^2+3*b^2+c^2+3*d^2
  by_cases hn : n = 0
  · dsimp [n] at hn
    have ha0 : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc0 : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd0 : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    apply MulOpposite.unop_injective
    simp [e, ha0, hb0, hc0, hd0]
  · let y := n⁻¹ • (a • (1:D)-b • w-c • j-d • (w*j))
    have inv : x.unop * y = 1 := by
      unfold y
      rw [mul_smul_comm, e, quatNorm w j hw hj ha, smul_smul]
      change (n⁻¹ * n) • (1:D) = 1
      rw [inv_mul_cancel₀ hn, one_smul]
    have eq : MulOpposite.op y * x = 1 := by
      apply MulOpposite.unop_injective
      exact inv
    have bad := congrArg p eq
    rw [map_mul, hx, mul_zero, map_one] at bad
    exact False.elim (zero_ne_one bad)

#print axioms quatInjective
end Q484.Crystal.NeroFirstCopy
