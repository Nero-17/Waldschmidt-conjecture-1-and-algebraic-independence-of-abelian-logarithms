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
  | ind n ih =>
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
        exact mul_ne_zero (ih (m+1) (by omega) (by simp [Nat.even_add,he] <;> decide))
          (pow_ne_zero _ (ih (m+3) (by omega) (by simp [Nat.even_add,he] <;> decide)))
      · simp only [if_neg he,eval_sub,eval_mul,eval_pow,zero,zero_pow (by decide : 2 ≠ 0),
          mul_zero,sub_zero,eval_one,mul_one]
        exact mul_ne_zero (ih (m+4) (by omega) (by simp [Nat.even_add,he] <;> decide))
          (pow_ne_zero _ (ih (m+2) (by omega) (by simp [Nat.even_add,he] <;> decide)))

theorem jetModelJinTwo (x y : k) (h : D.toAffine.Nonsingular x y)
    (ht : (2:ℕ) • (Point.some x y h : D.toAffine.Point) = 0) (n : ℕ) :
    n • (Point.some x y h : D.toAffine.Point) = 0 ↔ (D.ΨSq n).eval x = 0 := by
  have e := (jetModelNotTwo D x y h).mp ht
  have hz : D.Ψ₂Sq.eval x = 0 := by rw [← jetModelTwoSquare D x y h.1,e]; ring
  rw [ΨSq_ofNat,eval_mul,eval_pow]
  by_cases he : Even n
  · rw [if_pos he,hz,mul_zero]
    exact iff_of_true (jetLabelMultiple (even_iff_two_dvd.mp he) ht) rfl
  have base : D.Ψ₃.eval x ≠ 0 := by
    have hh := h
    rw [nonsingular_iff'] at hh
    have hx := hh.2.resolve_right (not_not.mpr e)
    rw [jetModelThirdIdentity D x y h]
    dsimp only
    rw [e]
    have ne : 3*x^2+2*D.a₂*x+D.a₄-D.a₁*y ≠ 0 := by
      intro z
      apply hx
      linear_combination -z
    simpa using neg_ne_zero.mpr (pow_ne_zero 2 ne)
  rw [if_neg he,eval_one,mul_one]
  refine iff_of_false ?_ (pow_ne_zero _ (jetModelOddUnit D x hz base n he))
  intro hp
  have z := addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp))
  rw [(Nat.prime_two.coprime_iff_not_dvd.mpr (mt even_iff_two_dvd.mpr he)).gcd_eq_one,one_smul] at z
  cases z
end Q484.CrystalFull
