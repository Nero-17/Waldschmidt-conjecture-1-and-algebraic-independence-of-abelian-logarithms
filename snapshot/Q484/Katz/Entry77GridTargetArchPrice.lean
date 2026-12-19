import Q484.Katz.Entry77JetTarget

namespace Q484.Katz
open scoped Classical
set_option maxHeartbeats 1800000

private theorem entry77ArchLog {a b k n C₀ H D J height B : ℝ}
    (ha : 1 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hn : 0 ≤ n) (hc : 0 ≤ C₀)
    (hh : 0 ≤ H) (hd : 0 ≤ D) (hj : 0 ≤ J) (ht : 0 ≤ height) (hB : 1 ≤ B) :
    J * Real.log (a * (1+b*(D+(D+H*k)+J*3))) +
      (n * Real.log (D+1) + height + 2*(H*Real.log (H+2)+C₀*(D+H))) +
      (D+(D+H*k)+J*3) * Real.log B ≤
      (a*(1+b*(k+3))+1+n+1+2*(1+C₀)+(k+3)) *
      (1+height+H+D+J) * (1+Real.log (2+H+D+J)+Real.log B) := by
  let W := 1+height+H+D+J
  let T := 2+H+D+J
  let Z := 1+Real.log T+Real.log B
  let A := a*(1+b*(k+3))
  have hp : 0 < a := by linarith
  have ht1 : 1 ≤ T := by unfold T; linarith
  have ht0 : 0 < T := by linarith
  have hw : 1 ≤ W := by unfold W; linarith
  have hw0 : 0 ≤ W := by linarith
  have hz : 1 ≤ Z := by unfold Z; linarith [Real.log_nonneg ht1, Real.log_nonneg hB]
  have hz0 : 0 ≤ Z := by linarith
  have ha0 : 0 < A := by unfold A; positivity
  have hdeg : D+(D+H*k)+J*3 ≤ (k+3)*T := by
    unfold T
    nlinarith [mul_nonneg hk hd, mul_nonneg hk hj]
  have hbase : Real.log (a*(1+b*(D+(D+H*k)+J*3))) ≤ (A+1)*Z := by
    calc
      _ ≤ Real.log (A*T) := by
        apply Real.log_le_log (by positivity)
        unfold A
        rw [mul_assoc a,add_mul,one_mul,mul_assoc b]
        exact mul_le_mul_of_nonneg_left (add_le_add ht1 (mul_le_mul_of_nonneg_left hdeg hb)) hp.le
      _ = Real.log A + Real.log T := Real.log_mul ha0.ne' ht0.ne'
      _ ≤ _ := by
        unfold Z at *
        nlinarith [Real.log_le_sub_one_of_pos ha0, Real.log_nonneg hB]
  have hdlog : Real.log (D+1) ≤ Z := by
    have h := Real.log_le_log (by positivity : 0 < D+1) (show D+1 ≤ T by unfold T; linarith)
    unfold Z
    linarith [Real.log_nonneg hB]
  have hhlog : Real.log (H+2) ≤ Z := by
    have h := Real.log_le_log (by positivity : 0 < H+2) (show H+2 ≤ T by unfold T; linarith)
    unfold Z
    linarith [Real.log_nonneg hB]
  have hb' : Real.log B ≤ Z := by unfold Z; linarith [Real.log_nonneg ht1]
  have hwz : W ≤ W*Z := le_mul_of_one_le_right hw0 hz
  have hdeg' : D+(D+H*k)+J*3 ≤ (k+3)*W := by
    unfold W
    nlinarith [mul_nonneg hk hd, mul_nonneg hk hj, mul_nonneg hk ht]
  calc
    _ ≤ W*((A+1)*Z) + (n*(W*Z) + W*Z + 2*(W*Z+C₀*(W*Z))) +
        (k+3)*W*Z := by
      have h₁ : J ≤ W := by unfold W; linarith
      have h₂ : height ≤ W*Z := le_trans (by unfold W; linarith) hwz
      have h₃ : H ≤ W := by unfold W; linarith
      have h₄ : D+H ≤ W*Z := le_trans (by unfold W; linarith) hwz
      have h₅ : Real.log (D+1) ≤ W*Z := hdlog.trans (le_mul_of_one_le_left hz0 hw)
      gcongr
      · exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le ha (le_add_of_nonneg_right (by positivity)))
      · exact Real.log_nonneg (by linarith)
      · exact Real.log_nonneg hB
    _ = _ := by unfold W Z A T; ring

theorem entry77GridTargetArchPrice (d k : ℕ) {G A' C₀ : ℝ}
    (hG : 0 ≤ G) (hA : 0 ≤ A') (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H D J B' : ℕ) (height : ℝ), 0 ≤ height → 1 ≤ B' →
    let D' := D+(D+H*k)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    let R₀ := ((D:ℝ)+1)^Fintype.card Entry77Vars * Real.exp height
    let archT := ((((d+1:ℕ):ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A')) * ((D'+J*3:ℕ):ℝ)))^J *
        (R₀ * Real.exp (2*cost)) * (B':ℝ)^(D'+J*3)
    Real.log (max 1 archT) ≤ C * (1+height+H+D+J) *
      (1+Real.log (2+(H:ℝ)+D+J)+Real.log B') := by
  refine ⟨(((d+1:ℕ):ℝ)+1)*(1+Fintype.card Entry77Aug * ((6+G)*(2*A')) * ((k:ℝ)+3))+
    1+Fintype.card Entry77Vars+1+2*(1+C₀)+((k:ℝ)+3), by positivity, ?_⟩
  intro H D J B' height ht hb D' cost R₀ archT
  have hB : (1:ℝ) ≤ B' := by exact_mod_cast hb
  have hBp : (0:ℝ) < B' := by linarith
  rcases le_total archT 1 with h | h
  · rw [max_eq_left h, Real.log_one]
    have hl := Real.log_nonneg (show (1:ℝ) ≤ 2+H+D+J by linarith)
    have hl' := Real.log_nonneg hB
    positivity
  rw [max_eq_right h]
  unfold archT R₀ cost D'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow]
  push_cast
  apply entry77ArchLog <;> first | assumption | positivity | linarith

#print axioms entry77GridTargetArchPrice
end Q484.Katz

