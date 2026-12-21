import Q484.CompareFull.JetCost
namespace Q484.Katz
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 1800000

theorem entry77RightScaleBound {m J n : ℕ} (p len : ℕ)
    (hm : 1 ≤ (m:ℝ)) (hr : 3 ≤ smoothR m)
    (hf : (n:ℝ) ≤ smoothR m) (hj : J ≤ jetOrder m)
    (hc : Real.logb 2 p * ((len:ℝ)+1) ≤ smoothR m) :
    Real.logb 2 p * ((J+n*(m-1) : ℕ):ℝ) * ((len:ℝ)+1) ≤ (m:ℝ)*smoothR m^42 := by
  let R := smoothR m
  have hr₁ : 1 ≤ R := by change 1 ≤ smoothR m; linarith
  have hr₀ := zero_lt_one.trans_le hr₁
  have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hr₁)
  have h₂ : (J:ℝ) < (m:ℝ)*R^40+1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hj) (Nat.ceil_lt_add_one (by positivity))
  have h₃ := mul_le_mul hf (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
    (Nat.cast_nonneg _) hr₀.le
  have h₄ := mul_le_mul_of_nonneg_left (le_self_pow₀ hr₁ (by decide : (40:ℕ) ≠ 0)) (Nat.cast_nonneg m)
  have hT : ((J+n*(m-1) : ℕ):ℝ) ≤ (m:ℝ)*R^41 := by
    change (n:ℝ)*((m-1:ℕ):ℝ) ≤ R*(m:ℝ) at h₃
    change 3 ≤ R at hr
    rw [Nat.cast_add,Nat.cast_mul,pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hr (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  rw [mul_right_comm, pow_succ (smoothR m) 41, ← mul_assoc, mul_comm _ (smoothR m)]
  exact mul_le_mul hc hT (Nat.cast_nonneg _) hr₀.le

theorem entry77RightScale {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (p len k d : ℕ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ J ≤ jetOrder m, Real.logb 2 p * ((J+full.card*(m-1) : ℕ):ℝ) * ((len:ℝ)+1) ≤
      (m:ℝ)*smoothR m^42 := by
  filter_upwards [nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1) (by norm_num : (0:ℝ)<1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 3),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (Real.logb 2 p * ((len:ℝ)+1)))]
    with i hf hm hr hc
  intro m β P₁ full J hj
  apply entry77RightScaleBound p len (by exact_mod_cast (show 1 ≤ m from hm)) hr _ hj hc
  have h := (Nat.cast_le (α:=ℝ)).mpr
    (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
  rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
  simp only [full,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun]
  exact h.trans (by simpa only [Real.rpow_one] using hf.1)

#print axioms entry77RightScale
end Q484.Katz
