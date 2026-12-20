import Q484.HeightFull.RankStopActualBudget
namespace Q484.Signed.Direct
open Q484.Scales Q484.MovingCompare Q484.CompareFull.Split Q484.Upper Filter
set_option maxHeartbeats 800000

theorem psiRankStopWindow {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (ha : 0 < α₁) (hα : α₁ ≤ exponent d k)
    (b a : ℕ) (hb : 34 ≤ b) :
    let C := 2*b+a+200
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := precision α₁ m Δ
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let M := (m:ℝ)*R^(b+a+271)
    let lim := P₀*R^(((C+130:ℕ):ℝ)-1)
    0 ≤ P ∧ M ≤ P ∧ P ≤ P₀ ∧
    (jetOrder m:ℝ) ≤ (m:ℝ)*R^(b+7) ∧
    (m:ℝ)*R^(b+a+200)*R^70 + 2*(P*R^(b+14)*R^(b+11)*R^70) ≤ lim := by
  intro C
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    psiRowM_precision scale b a ha, rankStopActualBudget scale hα b a]
    with i hm hd hr hM hbudget
  intro m Δ R P P₀ M lim
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hp : P ≤ P₀ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ Δ by exact_mod_cast hd)
      (mul_le_mul_of_nonneg_left hα (by norm_num))) (Nat.cast_nonneg _)
  obtain ⟨_,_,hn,_,_,_,_,_,hcost⟩ := hbudget
  refine ⟨hn.trans hM,hM,hp,?_,?_⟩
  · have hx : 1 ≤ (m:ℝ)*R^40 :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (one_le_pow₀ hr1)
    have hc : (jetOrder m:ℝ) ≤ (m:ℝ)*R^40 + 1 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*R^40)).le
    calc
      _ ≤ (m:ℝ)*R^40 * R := hc.trans (by nlinarith only [hx, mul_le_mul_of_nonneg_left hr2 (zero_le_one.trans hx)])
      _ = (m:ℝ)*R^41 := by rw [pow_succ R 40, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr1 (by omega)) (Nat.cast_nonneg _)
  · exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)) (by positivity))
      (by norm_num))) hcost
#print axioms psiRankStopWindow
end Q484.Signed.Direct
