import Q484.CrystalFull.JetModelHenselCharts
namespace Q484.CrystalFull
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1800000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelThirdIdentity (x y : k) (h : D.toAffine.Nonsingular x y) :
    let d := 2*y+D.a₁*x+D.a₃
    let v := 3*x^2+2*D.a₂*x+D.a₄-D.a₁*y
    D.Ψ₃.eval x = (3*x+D.a₂)*d^2-D.a₁*v*d-v^2 := by
  have e := (equation_iff _ _).mp h.1
  simp only [Ψ₃,b₂,b₄,b₆,b₈,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_ofNat]
  linear_combination -(12*x+4*D.a₂+D.a₁^2)*e

theorem jetModelOddUnit (x : k) (zero : D.Ψ₂Sq.eval x = 0) (base : D.Ψ₃.eval x ≠ 0)
    (n : ℕ) (odd : ¬ Even n) : (D.preΨ' n).eval x ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : Odd n := Nat.not_even_iff_odd.mp odd
    obtain ⟨m,rfl⟩ := hn
    match m with
    | 0 => simpa using (one_ne_zero : (1:k) ≠ 0)
    | 1 => simpa using base
    | m+2 =>
      rw [preΨ'_odd]
      by_cases he : Even m
      · simp only [if_pos he,eval_sub,eval_mul,eval_pow,zero,zero_pow (by decide : 2 ≠ 0),
          mul_zero,zero_sub,eval_one,mul_one,neg_ne_zero]
        exact mul_ne_zero (ih (m+1) (by omega) (by simp [Nat.even_add,he]))
          (pow_ne_zero _ (ih (m+3) (by omega) (by simp [Nat.even_add,he])))
      · simp only [if_neg he,eval_sub,eval_mul,eval_pow,zero,zero_pow (by decide : 2 ≠ 0),
          mul_zero,sub_zero,eval_one,mul_one]
        exact mul_ne_zero (ih (m+4) (by omega) (by simp [Nat.even_add,he]))
          (pow_ne_zero _ (ih (m+2) (by omega) (by simp [Nat.even_add,he])))
end Q484.CrystalFull
