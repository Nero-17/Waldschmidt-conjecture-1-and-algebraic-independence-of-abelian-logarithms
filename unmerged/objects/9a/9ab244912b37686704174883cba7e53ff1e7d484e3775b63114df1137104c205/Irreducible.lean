import Mathlib

namespace Q484.Signed
open Module

theorem signed_no_padic_root (p : ℕ) [hp : Fact p.Prime] (a : ℤ)
    (ha : (p : ℤ) ∣ a) (x : ℚ_[p]) :
    x ^ 2 - (a : ℚ_[p]) * x + p ≠ 0 := by
  intro h
  have ha' : ‖(a : ℚ_[p])‖ < 1 := by
    obtain ⟨b, rfl⟩ := ha
    rw [Int.cast_mul, Int.cast_natCast, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one _ _)).trans_lt Padic.norm_p_lt_one
  let y := (a : ℚ_[p]) - x
  have he : x * y = (p : ℚ_[p]) := by unfold y; linear_combination -h
  have hn := congrArg norm he
  rw [norm_mul] at hn
  have small : ‖x‖ < 1 ∨ ‖y‖ < 1 := by
    by_contra! hh
    exact (not_le.mpr Padic.norm_p_lt_one) (hn ▸ one_le_mul_of_one_le_of_one_le hh.1 hh.2)
  have sub (z : ℚ_[p]) (hz : ‖z‖ < 1) : ‖(a : ℚ_[p]) - z‖ < 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha' (by rwa [norm_neg]))
  have hx : ‖x‖ < 1 := small.elim id fun hy => by simpa [y] using sub y hy
  have hy : ‖y‖ < 1 := sub x hx
  have nx : x ≠ 0 := left_ne_zero_of_mul (he.trans_ne (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hpow : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  rw [Padic.norm_eq_zpow_neg_valuation nx] at hx
  have hv : -x.valuation ≤ -1 := by
    by_contra! ht
    exact hx.not_ge (one_le_zpow₀ hpow (by omega))
  have le : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation nx, Padic.norm_p, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ hpow hv
  exact (hn.symm.trans_lt (mul_lt_of_lt_one_right (norm_pos_iff.mpr nx) hy)).not_ge le

variable {L W : Type*} [Field L] [AddCommGroup W] [Module L W]

theorem signed_frobenius_invariants (p : ℕ) [Fact p.Prime] (a : ℤ)
    (ι : ℚ_[p] →+* L) (s : Basis (Fin 2) L W) (F : Module.End L W)
    (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) (hm : ∀ i j, s.repr (F (s j)) i = ι (M i j))
    (ht : M.trace = (a : ℚ_[p]) / p) (hd : M.det = 1 / (p : ℚ_[p])) :
    (LinearMap.toMatrix s s F).trace = (a : L) / p ∧
    (LinearMap.toMatrix s s F).det = 1 / (p : L) := by
  constructor
  · simpa only [Matrix.trace_fin_two, LinearMap.toMatrix_apply, hm, map_add,
      map_div₀, map_intCast, map_natCast] using congrArg ι ht
  · simpa only [Matrix.det_fin_two, LinearMap.toMatrix_apply, hm, map_sub,
      map_mul, map_div₀, map_one, map_natCast] using congrArg ι hd

theorem signed_frobenius_independent (p : ℕ) [hp : Fact p.Prime] (a : ℤ)
    (ha : (p : ℤ) ∣ a) (ι : ℚ_[p] →+* L) (s : Basis (Fin 2) L W) (F : Module.End L W)
    (M : Matrix (Fin 2) (Fin 2) ℚ_[p]) (hm : ∀ i j, s.repr (F (s j)) i = ι (M i j))
    (ht : M.trace = (a : ℚ_[p]) / p) (hd : M.det = 1 / (p : ℚ_[p])) :
    LinearIndependent L ![s 0, F (s 0)] := by
  have nz : M 1 0 ≠ 0 := by
    intro hz
    have pn : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [Matrix.trace_fin_two, eq_div_iff pn] at ht
    rw [Matrix.det_fin_two, hz, mul_zero, sub_zero, eq_div_iff pn] at hd
    apply signed_no_padic_root p a ha ((p : ℚ_[p]) * M 0 0)
    linear_combination (p : ℚ_[p]) * M 0 0 * ht - (p : ℚ_[p]) * hd
  have nc : ι (M 1 0) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr nz
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have h1 := congrArg (fun w => s.repr w 1) hc
  simp [hm] at h1
  have c1 : c 1 = 0 := (mul_eq_zero.mp h1).resolve_right nc
  rw [c1, zero_smul, add_zero] at hc
  have c0 : c 0 = 0 := (smul_eq_zero.mp hc).resolve_right (s.ne_zero 0)
  fin_cases i
  · exact c0
  · exact c1

#print axioms signed_no_padic_root
#print axioms signed_frobenius_invariants
#print axioms signed_frobenius_independent
end Q484.Signed
