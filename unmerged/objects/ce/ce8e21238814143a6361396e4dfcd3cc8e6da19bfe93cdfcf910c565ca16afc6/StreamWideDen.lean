import Q484.SingleCrystal.StreamPrincipalDen
namespace Q484.SingleCrystal
open Q484.Scales Filter Module Q484.Tensor Q484.HeightGrid Q484.Smooth NumberField
set_option maxHeartbeats 3000000
theorem streamWideDen {m D : ℕ → ℕ} (h : PaperScale m D) (k e p l : ℕ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (β : ℝ) (hβ : c+1 < β) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let t := U^100
    let W := (m i:ℝ)*smoothR (m i)^c
    let P := precision a (m i) (D i) / 2
    let q := upperQ a (m i) (D i)
    ∀ {F : Type} [Field F] [NumberField F] (A : Ideal (𝓞 F))
      (bits steps : ℕ), steps ≤ U → (bits:ℝ) ≤ W →
      normalizedLogNorm A ≤ precision a (m i) (D i)*smoothR (m i)^c * Real.log 2 →
      ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m i:ℝ) + q +
      (t:ℝ)*(2*(bits:ℝ)+(steps:ℝ)*(2*bits+(p:ℝ)*(normalizedLogNorm (A^l) / Real.log 2))) ≤
        P * smoothR (m i)^(β-1) := by
  let C := ((2 * (k * e + 1) : ℕ) : ℝ)
  let B := C / Real.log 2 + 5 + (p:ℝ)*l
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hB : 0 < B := by unfold B C; positivity
  filter_upwards [(h.U_R k 101 (show 0 < β-1-c by linarith)).def
      (show (0:ℝ) < 1/(2*B) by positivity),
    h.threshold (half_pos ha) 12, h.m_top.eventually (U_pos k),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hab hd hu hm hD hR
  intro U t W₀ P q F _ _ A bits steps hs hb₀ hn
  have hU : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U from hu)
  let W := precision a (m i) (D i)*smoothR (m i)^c
  have hR' := smoothR_pos (m i)
  have hd₁ : (1:ℝ) ≤ D i := by exact_mod_cast hD
  have hp : (m i:ℝ) ≤ precision a (m i) (D i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd₁ (by positivity))
  have hpW : precision a (m i) (D i) ≤ W :=
    le_mul_of_one_le_right (by unfold precision; positivity) (Real.one_le_rpow hR hc)
  have hb : (bits:ℝ) ≤ W := hb₀.trans (mul_le_mul_of_nonneg_right hp
    (Real.rpow_nonneg hR'.le _))
  have hW0 : 0 ≤ W := (Nat.cast_nonneg _).trans hb
  have ht : (1:ℝ) ≤ t := by unfold t; rw [Nat.cast_pow]; exact one_le_pow₀ hU
  let X := (t:ℝ)*((U:ℝ)*W)
  have hx : (t:ℝ)*((U:ℝ)*W) ≤ X := le_rfl
  have hUW : W ≤ (U:ℝ)*W := le_mul_of_one_le_left hW0 hU
  have hWX := hUW.trans ((le_mul_of_one_le_left (by positivity) ht).trans hx)
  have hq : 6*(q:ℝ) ≤ X := by
    refine (upperQ_bounds (a:=a) hm hD hd).2.trans (le_trans ?_ (hpW.trans hWX))
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hd₁ (by linarith : a ≤ 2*a)) (Nat.cast_nonneg _)
  have hpow : normalizedLogNorm (A^l) = (l:ℝ)*normalizedLogNorm A := by
    rw [normalizedLogNorm,normalizedLogNorm,map_pow,Nat.cast_pow,Real.log_pow,mul_div_assoc]
  have hnorm : normalizedLogNorm (A^l) / Real.log 2 ≤ (l:ℝ)*W := by
    rw [hpow,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ h₂).mpr hn) (by positivity)
  have hsteps : (steps:ℝ) ≤ U := by exact_mod_cast hs
  have hterm : (steps:ℝ)*(2*bits+(p:ℝ)*(normalizedLogNorm (A^l) / Real.log 2)) ≤
      (U:ℝ)*((2+(p:ℝ)*l)*W) := by
    apply le_trans (b := (steps:ℝ)*((2+(p:ℝ)*l)*W))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hb,mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg (α:=ℝ) p)]
    · exact mul_le_mul_of_nonneg_right hsteps (by positivity)
  have hlog : C * Real.logb 2 (m i:ℝ) ≤ (C / Real.log 2)*X := by
    have hmW : (m i:ℝ) ≤ W := hp.trans hpW
    rw [Real.logb,← mul_div_assoc, mul_div_right_comm C (Real.log (m i:ℝ))]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos (by positivity)).trans
      (by linarith : (m i:ℝ)-1 ≤ X)) (by unfold C; positivity)
  have hmain : (t:ℝ)*(2*(bits:ℝ)+(steps:ℝ)*(2*bits+(p:ℝ)*(normalizedLogNorm (A^l) / Real.log 2))) ≤
      (4+(p:ℝ)*l)*X := by
    calc
      _ ≤ (t:ℝ)*(2*((U:ℝ)*W)+(U:ℝ)*((2+(p:ℝ)*l)*W)) :=
        mul_le_mul_of_nonneg_left (add_le_add (by linarith) hterm) (by positivity)
      _ = (4+(p:ℝ)*l)*((t:ℝ)*((U:ℝ)*W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  apply le_trans (b := B*X)
  · unfold B
    change C * _ + _ + _ ≤ _
    linarith only [hlog,hmain,hq,Nat.cast_nonneg (α:=ℝ) q]
  · have h101 : (U:ℝ)^101 ≤ 1/(2*B) * smoothR (m i)^(β-1-c) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        abs_of_pos (Real.rpow_pos_of_pos hR' _), ← Real.rpow_natCast, Nat.cast_ofNat] using hab
    rw [Real.rpow_sub hR', ← mul_div_assoc] at h101
    have hpw : 2*B*(U:ℝ)^101*smoothR (m i)^c ≤ smoothR (m i)^(β-1) := by
      have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hR' c)).mp h101
      rw [one_div,← div_eq_inv_mul] at hh
      linarith only [(le_div_iff₀ (show 0 < 2*B by positivity)).mp hh]
    unfold X W P t
    rw [Nat.cast_pow]
    linarith only [mul_le_mul_of_nonneg_left hpw ((Nat.cast_nonneg _).trans hp)]
#print axioms streamWideDen
end Q484.SingleCrystal
