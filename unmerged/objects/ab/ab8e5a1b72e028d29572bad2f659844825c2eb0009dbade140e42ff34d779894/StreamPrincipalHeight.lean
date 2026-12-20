import Q484.Scales.Paper
namespace Q484.SingleCrystal
open Q484.Scales Filter
set_option maxHeartbeats 2000000

theorem streamPrincipalHeight {m D : ℕ → ℕ} (paper : PaperScale m D) (k : ℕ)
    {r c : ℝ} (hc : r < c) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let W := (m i:ℝ)*smoothR (m i)^r
      ∀ (n width dim wave rank M T bits₀ t : ℕ) (logCost : ℝ),
      0 < width → n+1 ≤ U → 3 ≤ t → (t:ℝ) ≤ W → 2*U+2*M+T+1 ≤ t →
      (wave:ℝ) ≤ 2^t → (rank:ℝ) ≤ 2^t → (dim:ℝ) ≤ 2^t → logCost ≤ W →
      (dim:ℝ)^(n+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
        ((wave:ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
          (rank:ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^n ≤
        1 + Real.sqrt (Fintype.card ((Fin 3 → Fin n → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^((m i:ℝ)*smoothR (m i)^c) := by
  filter_upwards [(paper.U_R k 1 (sub_pos.mpr hc)).def
    (show (0:ℝ) < 1/11 by norm_num)] with i hu
  intro U W n width dim wave rank M T bits₀ t logCost hwidth hn ht htop he hw hr hd hl
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg (smoothR_pos _).le _)] at hu
  have hu' : 11*(U:ℝ) ≤ smoothR (m i)^(c-r) := by unfold U; linarith only [hu]
  let B := (2:ℝ)^W
  have hB : (2:ℝ)^t ≤ B := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) htop
  have hb : 2 ≤ B := (show (2:ℝ) ≤ 2^t by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ t by omega)).trans hB
  have hb1 : 1 ≤ B := by linarith
  have hb0 := zero_le_one.trans hb1
  have hnoise : 2 / (2:ℝ)^bits₀ ≤ 2 :=
    div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hsum : B + 2 ≤ B^2 := by nlinarith
  have h1 : 1 + 2 / (2:ℝ)^bits₀ ≤ B^2 := by linarith only [hsum,hnoise,hb1]
  have h2 : (2:ℝ)^M + 2 / (2:ℝ)^bits₀ ≤ B^2 :=
    (add_le_add ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show M ≤ t by omega)).trans hB) hnoise).trans hsum
  have h3 : (2:ℝ)^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits₀ ≤ B^2 :=
    (add_le_add ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he).trans hB) hnoise).trans hsum
  have h4 : (2:ℝ)^logCost ≤ B^2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hl).trans
      (by change B ≤ B^2; linarith only [hsum])
  have hd' := hd.trans hB
  have hw' := hw.trans hB
  have hr' := hr.trans hB
  have hcard : 1 ≤ Real.sqrt (Fintype.card ((Fin 3 → Fin n → Fin 2) × (Fin 2 → Fin width))) := by
    haveI : NeZero width := ⟨hwidth.ne'⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast (show 1 ≤ Fintype.card ((Fin 3 → Fin n → Fin 2) × (Fin 2 → Fin width)) from Fintype.card_pos)
  calc
    _ ≤ B^(n+1) * (B^2)^2 * (B * (B^2 * B^2) + B * B^2 * B^2)^n := by gcongr
    _ ≤ B^(n+1) * (B^2)^2 * (B^6)^n := by
      have hs : B * (B^2 * B^2) + B * B^2 * B^2 ≤ B^6 := by
        convert mul_le_mul_of_nonneg_right hb (pow_nonneg hb0 5) using 1 <;> ring
      gcongr
    _ = B^(n+1+2*2+6*n) := by rw [pow_add B (n+1+2*2), pow_add B (n+1), pow_mul B 2, pow_mul B 6]
    _ ≤ (2:ℝ)^((m i:ℝ)*smoothR (m i)^c) := by
      unfold B
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have he' : ((n+1+2*2+6*n:ℕ):ℝ) ≤ 11*(U:ℝ) := by exact_mod_cast (show n+1+2*2+6*n ≤ 11*U by omega)
      have hR := smoothR_pos (m i)
      unfold W
      convert mul_le_mul_of_nonneg_left (he'.trans hu')
        (show 0 ≤ (m i:ℝ)*smoothR (m i)^r by positivity) using 1
      rw [mul_assoc, ← Real.rpow_add hR, show r + (c-r) = c by ring]
    _ ≤ _ := by
      exact le_add_of_nonneg_of_le zero_le_one (le_mul_of_one_le_left (by positivity) hcard)

#print axioms streamPrincipalHeight
end Q484.SingleCrystal
