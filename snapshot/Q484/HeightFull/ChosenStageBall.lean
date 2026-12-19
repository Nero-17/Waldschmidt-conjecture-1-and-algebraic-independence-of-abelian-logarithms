import Q484.SignedFull.DirectPsiRowM
namespace Q484.HeightGrid
open Filter Q484.Scales Q484.Signed.Direct

theorem chosenStageBall {m Δ : ℕ → ℕ} (scale : PaperScale m Δ)
    (b a p : ℕ) [Fact p.Prime] {α : ℝ} (hα : 0 < α) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision α (m i) (Δ i)
    let recvHeight := (m i:ℝ)*R^(b+200)
    let recv := (m i:ℝ)*R^(b+a+200)*R^70
    let M := (m i:ℝ)*R^(b+a+271)
    let ee := ⌈M / (Real.log p / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    0 ≤ recvHeight ∧ 0 ≤ P ∧ 0 ≤ M ∧ recv ≤ M ∧ recvHeight + R^192 ≤ M ∧
      M ≤ P ∧ Real.logb 2 p ≤ P ∧
      (ee:ℝ)*Real.logb 2 p ≤ 2*P ∧ (level:ℝ)*Real.logb 2 p ≤ 46*P := by
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    psiRowM_precision scale b a hα,
    scale.m_top.eventually (eventually_ge_atTop ⌈Real.logb 2 p⌉₊)] with i hm hr hMP hp
  intro R P recvHeight recv M ee level
  change 2 ≤ R at hr
  change M ≤ P at hMP
  obtain ⟨hv,hM,hc,hd⟩ := psiRowM (m i) R b a hr hm
  have hP := hM.trans hMP
  have hlog : Real.logb 2 p ≤ P := calc
    _ ≤ (m i : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hp)
    _ ≤ M := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith : 1 ≤ R))
    _ ≤ P := hMP
  have bound (x : ℝ) (hx : 0 ≤ x) :
      (⌈x / (Real.log p / Real.log 2)⌉₊:ℝ)*Real.logb 2 p ≤ x+P := by
    have hl : 0 < Real.logb 2 p := div_pos
      (Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)) (Real.log_pos (by norm_num))
    have he := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hx hl.le)).le hl.le
    rw [add_mul, div_mul_cancel₀ x hl.ne', one_mul] at he
    exact he.trans (add_le_add_right hlog _)
  have he : (ee:ℝ)*Real.logb 2 p ≤ 2*P := (bound M hM).trans (by linarith)
  refine ⟨hv,hP,hM,hc,hd,hMP,hlog,he,?_⟩
  unfold level
  push_cast
  linarith only [he,hlog,bound (40*P) (by positivity)]

#print axioms chosenStageBall
end Q484.HeightGrid
