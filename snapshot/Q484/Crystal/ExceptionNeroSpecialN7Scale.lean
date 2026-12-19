import Mathlib

namespace Q484.Crystal
open WeierstrassCurve Polynomial

theorem specialN7Scale {L : Type*} [Field L] [IsAlgClosed L] [CharP L 3]
    (W : WeierstrassCurve L) [W.IsElliptic]
    (h1 : W.a₁ = 0) (h2 : W.a₂ = 0) (h3 : W.a₃ = 0) :
    ∃ v : VariableChange L, v • W = ⟨0,0,0,-1,0⟩ := by
  have hc : (3 : L) = 0 := by simpa using CharP.cast_eq_zero L 3
  have h4 : W.a₄ ≠ 0 := by
    intro hz
    obtain ⟨hd⟩ := (inferInstance : W.IsElliptic)
    have h27 : (27 : L) = 0 := by
      rw [show (27 : L) = 3 ^ 3 by norm_num, hc, zero_pow (by decide : 3 ≠ 0)]
    apply hd.ne_zero
    simp [Δ, b₂, b₄, b₆, b₈, h1, h2, h3, hz, h27]
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root
    (C (1 : L) * X ^ 3 + C (0 : L) * X ^ 2 + C W.a₄ * X + C W.a₆)
    (by rw [degree_cubic one_ne_zero]; norm_num)
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hr
  have he : W.a₆ + r * W.a₄ + r ^ 3 = 0 := by linear_combination hr
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-W.a₄) (by decide : 0 < (4 : ℕ))
  have hn : u ≠ 0 := by
    intro h
    exact h4 (by simpa [h] using hu.symm)
  let t := Units.mk0 u hn
  have ht : (↑(t⁻¹) : L)^4 * W.a₄ = -1 := by
    have eq : W.a₄ = -(t : L)^4 := by change W.a₄ = -u^4; rw [hu, neg_neg]
    rw [eq, mul_neg, ← mul_pow, Units.inv_mul, one_pow]
  refine ⟨⟨t,r,0,0⟩, ?_⟩
  rw [WeierstrassCurve.ext_iff, variableChange_def]
  simp [h1, h2, h3, hc, he] <;> simpa using ht

end Q484.Crystal
