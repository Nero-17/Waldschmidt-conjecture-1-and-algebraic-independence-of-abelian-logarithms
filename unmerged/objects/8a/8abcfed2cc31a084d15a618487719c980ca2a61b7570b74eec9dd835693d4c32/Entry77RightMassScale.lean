import Q484.Katz.Entry77RightScale
namespace Q484.Katz
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 3000000

private theorem rightMassBound {R m C : ℝ} {a c n T D J degree : ℕ}
    (hr : 8 ≤ R) (hm : 0 ≤ m) (ha : (a:ℝ) ≤ R) (hc : (c:ℝ) ≤ 2*R)
    (hn : (n:ℝ) ≤ R) (hd : (D:ℝ) ≤ R) (hC : C ≤ R)
    (hT : (T:ℝ) ≤ m*R^41) (hj : 1 + (J:ℝ) ≤ Real.exp (R^2))
    (he : ((degree+1:ℕ):ℝ) ≤ Real.exp (R^2)) :
    let b := max 1 (C*((degree+1:ℕ):ℝ)^D)
    Real.log ((1+(a:ℝ)*c*b*(1+J:ℝ)^n)^T) ≤ m*R^45 := by
  intro b
  have hR : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  let E := Real.exp (R^2)
  have e : 2*R ≤ E := by unfold E; nlinarith [Real.add_one_le_exp (R^2)]
  have e₁ : 1 ≤ E := by linarith
  have e₀ : 0 < E := by linarith
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : b ≤ E*E^D := max_le (one_le_mul_of_one_le_of_one_le e₁ (one_le_pow₀ e₁))
    (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) he _) (by positivity) e₀.le)
  have hb₀ := zero_lt_one.trans_le hb
  have h : 1+(a:ℝ)*c*b*(1+J:ℝ)^n ≤ E*(E*E*(E*E^D)*E^n) := by
    have h₁ : 1 ≤ E*E*(E*E^D)*E^n := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le e₁ e₁)
        (one_le_mul_of_one_le_of_one_le e₁ (one_le_pow₀ e₁))) (one_le_pow₀ e₁)
    have h₂ : (a:ℝ)*c*b*(1+J:ℝ)^n ≤ E*E*(E*E^D)*E^n := by
      have h₃ : (a:ℝ) ≤ E := by linarith
      have h₄ := hc.trans e
      gcongr
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (show 2 ≤ E by linarith) (zero_le_one.trans h₁)]
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  refine (pow_le_pow_left₀ (by positivity) h T).trans ?_
  unfold E
  simp only [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hsum : R^2 + (R^2 + R^2 + (R^2 + (D:ℝ)*R^2) + (n:ℝ)*R^2) ≤ R^4 := by
    have h₁ : 4 + (D:ℝ) + n ≤ R^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg R)]
  exact (mul_le_mul hT hsum (by positivity) (by positivity)).trans_eq (by ring)

theorem entry77RightMassScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) (d D A : ℕ) (C : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := m*⌈R⌉₊^(k+65)
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → β)
    let T := jetOrder m + full.card*(m-1)
    ∀ degree : ℕ, degree ≤ m^A →
      let b := max 1 (C * ((degree+1:ℕ):ℝ)^D)
      Real.log ((1 + Fintype.card (↥(allSelections (Fin k) (β × Fin d))) *
        (Fintype.card (P ⊕ (Fin k → β)) : ℝ) * b *
        (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T) ≤ (m:ℝ)*R^45 := by
  filter_upwards [target_passive_scale scale k d 1, target_rows_real scale hk,
    nodeSelectionScale scale (Fin d) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    target_passive_scale scale A 1 1,
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop C),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (D:ℝ))]
    with i hs hn ha hf he hm hr hC hD
  intro m β R J₀ P full T degree hdegree b
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hR : 8 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have ha' : (Fintype.card ↥(allSelections (Fin k) (β × Fin d)):ℝ) ≤ R := by
    simpa only [Real.rpow_one] using ha.1
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hc : (Fintype.card (P ⊕ (Fin k → β)):ℝ) ≤ 2*R := by
    rw [Fintype.card_sum,Nat.cast_add,two_mul]
    exact add_le_add ((Nat.cast_le.mpr
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans ha') hf'
  have hT : (T:ℝ) ≤ (m:ℝ)*R^41 := by
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (jetOrder m:ℝ) < (m:ℝ)*R^40+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₄ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) (Nat.cast_nonneg m)
    simp only [T, full, collapsedFull, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  have hj : (J₀:ℝ)+d+1+J₀ ≤ Real.exp (R^2) := hs.1
  have he' : 1+(1:ℕ)*(1*(((m^A:ℕ):ℝ)+((m^A:ℕ):ℝ)*(↑(m*⌈R⌉₊^(A+65)):ℝ))) ≤ Real.exp (R^2) := he.2.2.1
  have he₁ : ((degree+1:ℕ):ℝ) ≤ Real.exp (R^2) := by
    rw [Nat.cast_add,Nat.cast_one]
    push_cast at he'
    have hm₂ := Nat.cast_le (α:=ℝ) |>.mpr hdegree
    rw [Nat.cast_pow] at hm₂
    linarith [show 0 ≤ (m:ℝ)^A*((m:ℝ)*(⌈R⌉₊:ℝ)^(A+65)) by positivity]
  exact rightMassBound hR (Nat.cast_nonneg _) ha' hc hn hD hC hT
    (by linarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) J₀]) he₁

#print axioms entry77RightMassScale
end Q484.Katz
