import Q484.SingleCrystal.ChainWideDyadicOutput
namespace Q484.JointCrystal
open Q484.Scales MvPolynomial
theorem chainWideCoeff {L X U : Type} [Field L] {m D d₀ w degQ bitsQ : ℕ} {H : ℝ}
    (q : U → MvPolynomial X L)
    (hr : 1 ≤ smoothR m) (hw : w ≤ d₀+1)
    (hdeg : ∀ u, (q u).totalDegree ≤ degQ)
    (hc : ∀ (τ : L →+* ℂ) u j, ‖τ ((q u).coeff j)‖ ≤ Real.exp H)
    (hd : (degQ:ℝ) ≤ m * smoothR m^w)
    (hh : H + bitsQ * Real.log 2 ≤ m * smoothR m^w)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let P₀ := precision 0 m D
    let M := ⌈P₀ * smoothR m ^ ((d₀+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    (∀ u, (q u).totalDegree ≤ deg) ∧
    ∀ u (τ : L →+* ℂ) j, ‖τ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2 := by
  intro P₀ M deg B₀
  have eq : P₀ = (m:ℝ) := by unfold P₀ precision; rw [mul_zero,Real.rpow_zero,mul_one]
  have hM : (m:ℝ)*smoothR m^w ≤ M := by
    unfold M
    refine le_trans ?_ (Nat.le_ceil _)
    rw [eq,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hw) (Nat.cast_nonneg _)
  constructor
  · intro u
    have hn : degQ ≤ M := by exact_mod_cast hd.trans hM
    exact (hdeg u).trans (hn.trans ((Nat.le_succ M).trans (Nat.le_mul_of_pos_left _ (by omega))))
  intro u τ j
  have he : H ≤ M := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans (hh.trans hM)
  have hc₁ : 1 ≤ ((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) := by
    have h := Real.log_nonneg hQ
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n+1)) (show 0 ≤ 3 + Real.log Q₀ by linarith)]
  have hb : Real.exp H ≤ B₀ := Real.exp_le_exp.mpr (he.trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hc₁))
  have hf : 1 ≤ Real.exp (F₀*P₀) := Real.one_le_exp (mul_nonneg hF (eq.symm ▸ Nat.cast_nonneg m))
  exact (hc τ u j).trans (hb.trans ((le_mul_of_one_le_right (Real.exp_pos _).le hf).trans
    (le_add_of_nonneg_right (by norm_num))))
#print axioms chainWideCoeff
end Q484.JointCrystal
