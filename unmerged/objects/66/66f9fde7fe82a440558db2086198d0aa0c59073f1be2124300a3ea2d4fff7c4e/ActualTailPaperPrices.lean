import Q484.SignedFull.ActualTailAllPrices
namespace Q484.ReceivingFull
open Q484.Scales Filter
set_option maxHeartbeats 2000000
theorem actual_tail_paper_prices {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) {α : ℝ} (ha : 0 < α)
    (dim : ℕ) (c E b : ℝ) (hc : 0 ≤ c) (he : c+4 ≤ E) :
    ∀ᶠ i in atTop,
    let J := jetOrder (seq i)
    let P := precision α (seq i) (deg i)
    let R := smoothR (seq i)
    let A := max J ⌈44 * P⌉₊
    let D := 2*(A+J)+A+(A+J)
    ∀ (scale L n sample q B count : ℕ) (H height recvHeight M a fee : ℝ),
    (scale:ℝ) ≤ (2:ℝ)^(R^c) → (L:ℝ) ≤ (2:ℝ)^(R^c) →
    1 < q → 0 ≤ M → 0 ≤ height → H + sample * height ≤ B * Real.log 2 →
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.factorial : ℝ)^count) ≤ (2:ℝ)^M →
    1 + count * (((sample:ℝ)+1)^count * (((sample:ℝ)+1)^count + 1)) ≤ (2:ℝ)^fee →
    a ≤ seq i * R^b → fee ≤ seq i * R^b → M ≤ seq i * R^b →
    Real.log n ≤ seq i * R^b * Real.log 2 →
    Real.log q ≤ seq i * R^b * Real.log 2 →
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let price := P * R^(E-1)
    4 ≤ R ∧ 1 ≤ price ∧
    (2:ℝ)^a + count * (((sample:ℝ)+1)^count * ((2:ℝ)^a * ((sample:ℝ)+1)^count + 1)) ≤ (2:ℝ)^price ∧
    (n:ℝ) * (Real.exp H * (q:ℝ)^m / (q:ℝ)^e)^2 ≤ (2:ℝ)^price ∧
    ((D:ℝ)+1)^dim ≤ (2:ℝ)^price ∧
    (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^D)^dim ≤ (2:ℝ)^price := by
  filter_upwards [actual_tail_node_scale paper ha dim c E hc he,
    paper.m_top.eventually (eventually_ge_atTop 1), paper.D_top.eventually (eventually_ge_atTop 1),
    paper.absorb 0 1 0 b (show 0 < 2*α by positivity),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (max 96 (dim:ℝ)))]
    with i hd hm hD hab hr
  intro J P R A D scale L n sample q B count H height recvHeight M a fee hs hl hq hM hh hb hsize hcst ha' hf hm' hn hqp
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have h₉₆ : 96 ≤ R := (le_max_left _ _).trans hr
  have hdim : (dim:ℝ) ≤ R := (le_max_right _ _).trans hr
  simp only [Real.rpow_zero,one_mul] at hab
  have hbound : (seq i:ℝ)*R^b ≤ P*R^(E-2) :=
    (show (seq i:ℝ)*R^b ≤ P from mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow (by linarith) (by linarith)))
  have hlog := mul_le_mul_of_nonneg_right hbound (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  exact actual_tail_all_prices P R c E D dim scale L n sample q B count H height recvHeight M a fee
    hp h₉₆ hd.1 hdim hc he hs hl hq hM hh hb hsize hcst
    (ha'.trans hbound) (hf.trans hbound) (hm'.trans hbound) (hn.trans hlog) (hqp.trans hlog)
#print axioms actual_tail_paper_prices
end Q484.ReceivingFull
