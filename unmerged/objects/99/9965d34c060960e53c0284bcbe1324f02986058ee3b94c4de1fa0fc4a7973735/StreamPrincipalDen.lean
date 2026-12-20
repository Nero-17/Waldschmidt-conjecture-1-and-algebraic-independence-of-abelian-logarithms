import Q484.SingleCrystal.StreamHalfScale
import Q484.SingleCrystal.DyadicStreamBlock
import Q484.SingleCrystal.ChainDiscThreshold
namespace Q484.SingleCrystal
open Q484.Scales Filter Module Q484.Tensor Q484.HeightGrid Q484.Smooth NumberField
set_option maxHeartbeats 3000000
theorem streamPrincipalField {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (F : ℕ → Type) [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    (k e : ℕ) (C : ℝ)
    (hf : ∀ᶠ j in atTop, (finrank ℚ (F j):ℝ) + Q484.Division.rootDiscr (F j) ≤ C*((m j ^ k:ℕ):ℝ)^e) :
    ∀ᶠ j in atTop, 0 < m j ∧ C ≤ (m j:ℝ) ∧
      (finrank ℚ (F j):ℝ) + Q484.Division.rootDiscr (F j) ≤ C*((m j ^ k:ℕ):ℝ)^e := by
  filter_upwards [hf,hm.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop C)] with j h h₁ h₂
  exact ⟨h₁,h₂,h⟩

theorem streamPrincipalDen {m D : ℕ → ℕ} (h : PaperScale m D) (k e p l : ℕ)
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (β : ℝ) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let t := U^100
    let W := (m i:ℝ)*smoothR (m i)^c
    let P := precision a (m i) (D i) / 2
    let q := upperQ a (m i) (D i)
    ∀ {F : Type} [Field F] [NumberField F] (A : Ideal (𝓞 F))
      (bits steps : ℕ), steps ≤ U → (bits:ℝ) ≤ W →
      normalizedLogNorm A ≤ W * Real.log 2 →
      ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m i:ℝ) + q +
      (t:ℝ)*(2*(bits:ℝ)+(steps:ℝ)*(2*bits+(p:ℝ)*(normalizedLogNorm (A^l) / Real.log 2))) ≤
        P * smoothR (m i)^(β-1) := by
  let C := ((2 * (k * e + 1) : ℕ) : ℝ)
  let B := C / Real.log 2 + 5 + (p:ℝ)*l
  filter_upwards [h.absorb k 1 101 c ha,h.absorb k (2*B) 0 (-(β-1)) ha,
    h.threshold (half_pos ha) 12, h.m_top.eventually (U_pos k),
    h.m_top.eventually (eventually_ge_atTop 1), h.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i hr hP hd hu hm hD hR
  intro U t W P q F _ _ A bits steps hs hb hn
  have hU : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U from hu)
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (Real.one_le_rpow hR hc)
  have hW0 : 0 ≤ W := by linarith
  have ht : (1:ℝ) ≤ t := by unfold t; rw [Nat.cast_pow]; exact one_le_pow₀ hU
  let X := (m i:ℝ)*(D i:ℝ)^a
  have hx : (t:ℝ)*((U:ℝ)*W) ≤ X := by
    have h' : (U:ℝ)^101 * smoothR (m i)^c ≤ (D i:ℝ)^a := by
      simpa only [one_mul,← Real.rpow_natCast,Nat.cast_ofNat] using hr
    unfold t W X
    rw [Nat.cast_pow]
    convert mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α:=ℝ) (m i)) using 1
    ring
  have hUW : W ≤ (U:ℝ)*W := le_mul_of_one_le_left hW0 hU
  have hWX := hUW.trans ((le_mul_of_one_le_left (by positivity) ht).trans hx)
  have hX := hW.trans hWX
  have hX0 := zero_le_one.trans hX
  have hq : 6*(q:ℝ) ≤ X := (upperQ_bounds (a:=a) hm hD hd).2

  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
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
    have hmW : (m i:ℝ) ≤ W := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hR hc)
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
  have hp : 2*B ≤ (D i:ℝ)^a * smoothR (m i)^(β-1) := by
    rw [Real.rpow_zero,mul_one,Real.rpow_neg (smoothR_pos _).le,← div_eq_mul_inv] at hP
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (smoothR_pos _) _)).mp hP
  have hPX : P = X*(D i:ℝ)^a / 2 := by
    unfold P precision X
    rw [mul_assoc,← Real.rpow_add (by exact_mod_cast (show 0 < D i from hD)),two_mul]
  apply le_trans (b := B*X)
  · unfold B
    change C * _ + _ + _ ≤ _
    linarith only [hlog,hmain,hq,Nat.cast_nonneg (α:=ℝ) q]
  · rw [hPX]
    linarith only [mul_le_mul_of_nonneg_left hp hX0]
#print axioms streamPrincipalField
#print axioms streamPrincipalDen
end Q484.SingleCrystal

