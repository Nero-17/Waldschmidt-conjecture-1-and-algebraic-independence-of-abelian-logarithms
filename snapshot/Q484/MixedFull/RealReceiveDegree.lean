import Q484.Compression.CollapsedRank
import Q484.Upper.NodeSelectionScale
import Q484.MovingCompare.Spaces

namespace Q484.Mixed
open Q484.Scales Q484.Compression Q484.Upper Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2400000

/-- §3.6. A common integral degree for the interpolation budget and the substituted entries. -/
theorem realReceiveDegree {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (k d deg : ℕ) {b₀ w : ℝ} (hb₀ : 43 ≤ b₀) (hw : w ≤ b₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let size := (m:ℝ)*(D i:ℝ)^(2*exponent d k)
    let d₁ := ⌊size*R^b₀⌋₊
    (J+full.card*(m-1))*deg ≤ d₁ ∧ (d₁:ℝ) ≤ size*R^b₀ ∧
      ∀ n : ℕ, (n:ℝ) ≤ size*R^w → n ≤ d₁ := by
  have lim := exp_little (F := fun i => (auxU 1 (M i):ℝ)) (G := fun i => smoothR (M i))
    ((hm.eventually (U_pos 1)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (smooth_top.comp hm) ((U_log 1).comp_tendsto hm) (k:ℝ) (by norm_num : (0:ℝ) < 1)
  have ht : Tendsto (fun i => Real.log (M i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [lim.bound (by norm_num : (0:ℝ) < 1),
    ht.eventually (eventually_ge_atTop (Real.log 2)),
    hm.eventually (eventually_ge_atTop 1), hd.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 8),
    (smooth_top.comp hm).eventually (eventually_ge_atTop (deg:ℝ))]
    with i hf hlog hmi hdi hr hdeg
  intro m β R J P₁ full size d₁
  let T := J+full.card*(m-1)
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hmi)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hR : 8 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR₁
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have hx : 1 ≤ X m := by
      unfold X Real.logb
      rw [le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
      exact hlog
    have hceil : ⌈X m^3⌉₊ ≤ auxU 1 m :=
      Nat.ceil_mono (pow_le_pow_right₀ hx (by norm_num : 3 ≤ 10*1))
    change ‖(auxU 1 m:ℝ)^(k:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hf
    rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg hR₀.le] at hf
    simp only [β, Fintype.card_fun, Fintype.card_fin]
    exact (Nat.cast_le.mpr (Nat.pow_le_pow_left hceil k)).trans
      (by rw [Nat.cast_pow]; exact hf)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^41 := by
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (J:ℝ) < (m:ℝ)*R^20+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁
      (by decide : 20 ≤ 40)) hm₀.le
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) hm₀.le
    simp only [T, full, collapsedFull, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  have hd₁ : 1 ≤ (D i:ℝ) := hdi
  have hs : (m:ℝ) ≤ size := le_mul_of_one_le_right hm₀.le
    (Real.one_le_rpow hd₁ (by unfold exponent; positivity : 0 ≤ 2*exponent d k))
  have hs₀ := hm₀.le.trans hs
  refine ⟨?_, Nat.floor_le (by positivity), ?_⟩
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _ ≤ (m:ℝ)*R^41*R := mul_le_mul hT hdeg (Nat.cast_nonneg deg) (by positivity)
      _ = (m:ℝ)*R^42 := by rw [pow_succ R 41, mul_assoc]
      _ ≤ size*R^b₀ := by
        refine mul_le_mul hs ?_ (by positivity) (hm₀.le.trans hs)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num; linarith)
  · intro n hn
    exact Nat.le_floor (hn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR₁ hw) hs₀))

#print axioms realReceiveDegree
end Q484.Mixed
