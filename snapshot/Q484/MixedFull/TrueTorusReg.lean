import Q484.MixedFull.TorusJetWeightLocal
import Q484.MixedFull.TorusJet

namespace Q484.Mixed
open NumberField
open scoped Classical
set_option maxHeartbeats 1200000
variable {F T : Type} [Field F] [Fintype T] {d J : ℕ} {A b B : ℝ}

private theorem trueTorusCharacter (x : T → ℝ) (a : T → ℤ)
    (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hb : 0 ≤ b)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, x i ≤ Real.exp b)
    (hi : ∀ i, (x i)⁻¹ ≤ Real.exp b) :
    (∏ i, (x i) ^ a i) ≤ Real.exp (A * b) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hb))
  rw [Finset.sum_mul, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => (zpow_pos (hx i) _).le) fun i _ => ?_
  rw [← Real.log_le_iff_le_exp (zpow_pos (hx i) _), Real.log_zpow]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine abs_le.mpr ⟨?_, (Real.log_le_iff_le_exp (hx i)).mpr (hy i)⟩
  have h := (Real.log_le_iff_le_exp (inv_pos.mpr (hx i))).mpr (hi i)
  rw [Real.log_inv] at h
  linarith

theorem trueTorusFinite [NumberField F] (v : FinitePlace F) (y : T → Fˣ)
    (a : T → ℤ) (w : Fin d → ℤ) (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hb : 0 ≤ b)
    (hy : ∀ i, v (y i : F) ≤ Real.exp b) (hi : ∀ i, v ((y i : F)⁻¹) ≤ Real.exp b)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    v (torusJet y a (fun i => (w i : F)) k) ≤ Real.exp (A * b) * (v (J.factorial : F))⁻¹ := by
  have hc := trueTorusCharacter (fun i => v (y i : F)) a ha hb
    (fun i => v.val.pos (y i).ne_zero) hy (fun i => by simpa only [map_inv₀] using hi i)
  have hp : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))
  have hv : v (J.factorial : F) ≤ v ((∏ i, (k i).factorial : ℕ) : F) := by
    obtain ⟨t,ht⟩ := dvd_trans (torus_weight_dvd k Finset.univ) (Nat.factorial_dvd_factorial hk)
    rw [ht, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.val.nonneg _)
      ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v))
  rw [torusJet, map_mul]
  refine mul_le_mul (by simpa only [map_prod, map_zpow₀] using hc) ?_
    (v.val.nonneg _) (Real.exp_pos _).le
  rw [Finset.prod_div_distrib, div_eq_mul_inv, map_mul, map_inv₀, ← Nat.cast_prod]
  refine (mul_le_of_le_one_left (inv_nonneg.mpr (v.val.nonneg _)) ?_).trans (inv_anti₀ hp hv)
  rw [map_prod]
  refine Finset.prod_le_one₀ (fun i _ => v.val.nonneg _) fun i _ => ?_
  rw [map_pow]
  refine pow_le_one₀ (v.val.nonneg _) ?_
  exact (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_intCast_le_one
    (by simp) (map_one v) (fun x => v.val.map_neg x)

theorem trueTorusArch (σ : F →+* ℂ) (y : T → Fˣ) (a : T → ℤ) (w : Fin d → ℤ)
    (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hb : 0 ≤ b)
    (hy : ∀ i, ‖σ (y i : F)‖ ≤ Real.exp b) (hi : ∀ i, ‖σ ((y i : F)⁻¹)‖ ≤ Real.exp b)
    (hw : ∀ i, |(w i : ℝ)| ≤ B) (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖σ (torusJet y a (fun i => (w i : F)) k)‖ ≤ Real.exp (A * b) * (max 1 B)^J := by
  have hc := trueTorusCharacter (fun i => ‖σ (y i : F)‖) a ha hb
    (fun i => norm_pos_iff.mpr ((map_ne_zero σ).mpr (y i).ne_zero)) hy
    (fun i => by simpa only [map_inv₀, norm_inv] using hi i)
  rw [torusJet, map_mul, norm_mul]
  refine mul_le_mul (by simpa only [map_prod, map_zpow₀, norm_prod, norm_zpow] using hc)
    ?_ (norm_nonneg _) (Real.exp_pos _).le
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left 1 B) hk)
  rw [map_prod, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [map_div₀, norm_div, map_pow, norm_pow, map_intCast, Complex.norm_intCast,
    map_natCast, Complex.norm_natCast]
  refine (div_le_self (by positivity) ?_).trans
    (pow_le_pow_left₀ (abs_nonneg _) ((hw i).trans (le_max_right _ _)) _)
  exact_mod_cast (show 1 ≤ (k i).factorial from Nat.factorial_pos _)

end Q484.Mixed
