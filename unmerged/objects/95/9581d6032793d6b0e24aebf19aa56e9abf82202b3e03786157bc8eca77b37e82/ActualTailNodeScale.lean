import Q484.SignedFull.ActualTailScale
import Q484.SignedFull.ActualTailNodePrices
namespace Q484.ReceivingFull
open Q484.Scales Filter
set_option maxHeartbeats 2600000

theorem actual_tail_node_scale_bound (P R c E : ℝ) (D dim scale L : ℕ)
    (hp : 1 ≤ P) (hr : 5 ≤ R) (hD : (D:ℝ) ≤ P*R)
    (hdim : (dim:ℝ) ≤ R) (hc : 0 ≤ c) (he : c+4 ≤ E)
    (hs : (scale:ℝ) ≤ (2:ℝ)^(R^c)) (hl : (L:ℝ) ≤ (2:ℝ)^(R^c)) :
    ((D:ℝ)+1)^dim ≤ (2:ℝ)^(P*R^(E-1)) ∧
    (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^D)^dim ≤ (2:ℝ)^(P*R^(E-1)) := by
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hp₀ : 0 < P := by linarith
  have hb := Real.one_le_rpow hr₁ hc
  let b := (2:ℝ)^(R^c)
  have hb₂ : 2 ≤ b := by
    simpa [b] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb
  have hb₁ : 1 ≤ b := by linarith
  have hsite : ((1 + scale*(L+L*L+L*L) : ℕ):ℝ) ≤ (2:ℝ)^(R^(c+1)) := by
    push_cast
    calc
      _ ≤ 1 + b*(b+b*b+b*b) := by gcongr
      _ ≤ 4 * b^3 := by
        have h₁ : 1 ≤ b^3 := one_le_pow₀ hb₁
        have h₂ : b^2 ≤ b^3 := pow_le_pow_right₀ hb₁ (by decide)
        nlinarith
      _ ≤ b^2 * b^3 := by gcongr; nlinarith
      _ = (2:ℝ)^(R^c * 5) := by
        rw [← pow_add]
        unfold b
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [Real.rpow_add_one hr₀.ne']
        exact mul_le_mul_of_nonneg_left hr (by positivity)
  have hbnd (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ (2:ℝ)^(R^(c+1))) :
      (x^D)^dim ≤ (2:ℝ)^(P*R^(E-1)) := by
    refine (pow_le_pow_left₀ (pow_nonneg hx D) (pow_le_pow_left₀ hx hx' D) dim).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    calc
      _ ≤ R^(c+1)*(P*R)*R := by gcongr
      _ = P*R^(c+1+1+1) := by
        rw [Real.rpow_add_one hr₀.ne' (c+1+1), Real.rpow_add_one hr₀.ne' (c+1)]
        ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨?_,hbnd _ (by positivity) hsite⟩
  have hn : (D:ℝ)+1 ≤ (2:ℝ)^D := by
    exact_mod_cast (Nat.lt_two_pow_self (n := D))
  refine (pow_le_pow_left₀ (by positivity) hn dim).trans (hbnd 2 (by norm_num) ?_)
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (Real.one_le_rpow hr₁ (by linarith : 0 ≤ c+1))

theorem actual_tail_node_scale {m D : ℕ → ℕ} (paper : PaperScale m D) {α : ℝ} (ha : 0 < α)
    (dim : ℕ) (c E : ℝ) (hc : 0 ≤ c) (he : c+4 ≤ E) :
    ∀ᶠ i in atTop,
    let J := jetOrder (m i)
    let P := precision α (m i) (D i)
    let R := smoothR (m i)
    let A := max J ⌈44 * P⌉₊
    let degree := 2*(A+J)+A+(A+J)
    (degree:ℝ) ≤ P*R ∧ 4 ≤ R ∧ 1 ≤ P*R^(E-1) ∧
    ∀ scale L : ℕ, (scale:ℝ) ≤ (2:ℝ)^(R^c) → (L:ℝ) ≤ (2:ℝ)^(R^c) →
      ((degree:ℝ)+1)^dim ≤ (2:ℝ)^(P*R^(E-1)) ∧
      (((1 + scale*(L+L*L+L*L) : ℕ):ℝ)^degree)^dim ≤ (2:ℝ)^(P*R^(E-1)) := by
  filter_upwards [actual_tail_scale paper ha 1 1 0 (by norm_num) le_rfl,
    paper.m_top.eventually (eventually_ge_atTop 1), paper.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (max 5 (dim:ℝ)))]
    with i hd hm hD hr
  intro J P R A degree
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hD) (by positivity))
  have h₅ : 5 ≤ R := (le_max_left _ _).trans hr
  have hdim : (dim:ℝ) ≤ R := (le_max_right _ _).trans hr
  refine ⟨hd.2.2.1,by linarith,one_le_mul_of_one_le_of_one_le hp
    (Real.one_le_rpow (by linarith) (by linarith)),?_⟩
  exact fun scale L => actual_tail_node_scale_bound P R c E degree dim scale L hp h₅ hd.2.2.1 hdim hc he

#print axioms actual_tail_node_scale
end Q484.ReceivingFull
