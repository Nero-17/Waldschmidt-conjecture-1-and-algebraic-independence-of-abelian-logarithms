import Q484.SignedFull.DirectGridTensorAbsorb

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor MvPolynomial
open Q484.Scales Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 2500000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem gridTensorActual (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (eD : ℕ)
    {m D : ℕ → ℕ} (scale : PaperScale m D) (k : ℕ)
    {e : ℝ} (he : 0 < e) (loss : ℝ) :
    ∀ᶠ i in atTop,
      let t := (auxU k (m i))^100
      let P₀ := (m i:ℝ)*(D i:ℝ)^e
      let ρ := smoothR (m i)
      let bound := (2:ℝ)^(P₀*ρ^loss)
      0 ≤ bound ∧ ∀ d : ℕ, d ≤ (m i)^eD → ∀ radius : ℝ, radius ≤ 1 →
        ∀ j : MarkParam I J → Fin (t*d+1), ‖gridTensor row col r U f a (some j)‖ + radius ≤ bound := by
  have small := ((scale.U_R k ((100:ℕ):ℝ) zero_lt_one).trans
    (scale.R_D 1 zero_lt_one)).trans (scale.D_m 1 zero_lt_one)
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (gridTensorAbsorb row col r U f a (eD+2)),
    small.def zero_lt_one,(scale.R_D (-loss) he).def zero_lt_one] with i hm fit ht hρ
  intro t P₀ ρ bound
  refine ⟨by unfold bound; positivity,?_⟩
  intro d hd radius hr j
  rw [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Nat.abs_cast] at ht
  have ht' : t ≤ m i := by unfold t; exact_mod_cast ht
  have hL : t*d+1 ≤ (m i)^(eD+2) := by
    have h := Nat.mul_le_mul ht' hd
    have hp : 1 ≤ (m i)^(eD+1) := Nat.one_le_pow _ _ (by omega)
    rw [mul_comm (m i), ← pow_succ] at h
    rw [pow_succ]
    refine (Nat.add_le_add h hp).trans ?_
    rw [← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hm
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) _),abs_of_nonneg (by positivity)] at hρ
  have hρ₀ : 0 < ρ := smoothR_pos _
  have hD : 1 ≤ (D i:ℝ)^e * ρ^loss := by
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hρ₀ _),one_div,← Real.rpow_neg hρ₀.le]
    exact hρ
  refine (add_le_add le_rfl hr).trans ((fit _ (by omega) hL j).trans ?_)
  unfold bound P₀
  rw [← Real.rpow_natCast, mul_assoc]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right (by positivity) hD)

#print axioms gridTensorActual
end Q484.Signed.Direct
