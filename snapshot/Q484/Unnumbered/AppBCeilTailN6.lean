import Q484.Unnumbered.AppBPriceTailN6

namespace Q484.Unnumbered
open Filter Asymptotics
open scoped Classical

noncomputable def appBTailLoadN6 (mass width : ℝ) : ℝ :=
  mass / (2 : ℝ) ^ ⌈Real.logb 2 (256 * mass / width)⌉₊

theorem appBTailRatioN6 (mass width : ℝ) (hw : 0 < width) (hm : width ≤ 256 * mass) :
    width / 512 < appBTailLoadN6 mass width ∧ appBTailLoadN6 mass width ≤ width / 256 := by
  let n := ⌈Real.logb 2 (256 * mass / width)⌉₊
  have ht : 1 ≤ 256 * mass / width := (le_div_iff₀ hw).mpr (by simpa using hm)
  have hl : 0 ≤ Real.logb 2 (256 * mass / width) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg ht) (Real.log_nonneg (by norm_num))
  have he : (2 : ℝ) ^ (Real.logb 2 (256 * mass / width)) = 256 * mass / width := by
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb,
      mul_comm (Real.log 2), div_mul_cancel₀ _ hlog, Real.exp_log (zero_lt_one.trans_le ht)]
  have hlo : 256 * mass / width ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← he]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hhi : (2 : ℝ) ^ n < (256 * mass / width) * 2 := by
    rw [← Real.rpow_natCast]
    calc
      _ < (2 : ℝ) ^ (Real.logb 2 (256 * mass / width) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (Nat.ceil_lt_add_one hl)
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), he, Real.rpow_one]
  change width / 512 < mass / (2 : ℝ) ^ n ∧ mass / (2 : ℝ) ^ n ≤ width / 256
  rw [div_mul_eq_mul_div, lt_div_iff₀ hw] at hhi
  rw [div_le_iff₀ hw] at hlo
  constructor
  · apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
    linarith
  · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
    linarith

theorem appBCeilTailN6 {ι : Type} {l : Filter ι} (E : ι → ℕ) (U : ι → Type*)
    (F W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (width mass err : ι → ℝ)
    (little : err =o[l] (fun i => appBTailLoadN6 (mass i) (width i)))
    (scale : ∀ᶠ i in l, 0 < width i ∧ width i < (E i : ℝ) / 100 ∧ width i ≤ 256 * mass i)
    (data : ∀ᶠ i in l, ∀ u : U i, ∀ x y,
      CompressedPathsN6 (E i) (appBTailLoadN6 (mass i) (width i)) (err i)
        (F i u x y) (W i u x y)) :
    ∀ᶠ i in l, ∀ u : U i, ∀ x y, CompressedEntryN6 (E i) (F i u x y) (W i u x y) :=
  appBPriceTailN6 E U F W width (fun i => appBTailLoadN6 (mass i) (width i)) err little
    (scale.mono fun _ h => ⟨h.2.1, appBTailRatioN6 _ _ h.1 h.2.2⟩) data

#print axioms appBCeilTailN6
end Q484.Unnumbered
