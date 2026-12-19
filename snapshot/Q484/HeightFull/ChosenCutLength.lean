import Q484.HeightFull.ChosenGeneratorRegion
namespace Q484.HeightGrid
open Q484.Scales
noncomputable section
def chosenCutLength (bits v : ℕ) (R : ℝ) := ⌈24 * (bits:ℝ) * R^v⌉₊
theorem chosenCutLength_spec {bits v : ℕ} {R η : ℝ} (hR : 2 ≤ R)
    (hb : 1 ≤ bits) (hη : (R^v)⁻¹ ≤ η) :
    0 < chosenCutLength bits v R ∧
    8 * ((bits : ℝ) / (R^v)⁻¹ + 2 * bits / η) ≤ chosenCutLength bits v R ∧
    (chosenCutLength bits v R : ℝ) ≤ 25 * bits * R^v := by
  have h₁ : 1 ≤ R := by linarith
  have h₂ : 1 ≤ R^v := one_le_pow₀ h₁
  have h₃ : 1 ≤ (bits:ℝ) := by exact_mod_cast hb
  have h₄ : 1 ≤ (bits:ℝ)*R^v := one_le_mul_of_one_le_of_one_le h₃ h₂
  have hp : 0 < 24 * (bits:ℝ) * R^v := by linarith
  unfold chosenCutLength
  refine ⟨Nat.ceil_pos.mpr hp,?_,?_⟩
  · refine le_trans ?_ (Nat.le_ceil _)
    have h := div_le_div_of_nonneg_left (show 0 ≤ 2*(bits:ℝ) by positivity)
      (inv_pos.mpr (by linarith : 0 < R^v)) hη
    simp only [div_inv_eq_mul] at h ⊢
    linarith
  · exact (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)

theorem chosenCutLength_side {bits v m k : ℕ} {R P a : ℝ} (hR : 2 ≤ R)
    (hb : 1 ≤ bits) (hbits : (bits:ℝ) ≤ P * R^a)
    (hk : 2 ≤ k) (hsize : P * R^(a + v + 47) ≤ (m:ℝ)^2) :
    let l := chosenCutLength bits v R
    l ≤ m^2 ∧ l * ⌊R⌋₊^40 ≤ m^k ∧
    ((3 * (l * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ P * R^(a + v + 47) := by
  intro l
  have h₁ : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have h₂ : 1 ≤ R^v := one_le_pow₀ h₁
  have h₃ : 1 ≤ (bits:ℝ) := by exact_mod_cast hb
  have h₄ : (75:ℝ) ≤ R^7 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 7
    norm_num at h
    linarith
  have hl : (l:ℝ) ≤ 25 * bits * R^v := (chosenCutLength_spec (v:=v) hR hb le_rfl).2.2
  have htot : ((3 * (l * ⌊R⌋₊^40) : ℕ) : ℝ) ≤ P * R^(a + v + 47) := by
    push_cast
    rw [Real.rpow_add hp,Real.rpow_add hp,Real.rpow_natCast,show (47:ℝ) = ((47:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ ≤ 3 * ((25 * (bits:ℝ) * R^v) * R^40) := by gcongr; exact Nat.floor_le hp.le
      _ = 75 * ((bits:ℝ) * R^v * R^40) := by ring
      _ ≤ R^7 * ((P * R^a) * R^v * R^40) := by gcongr
      _ = _ := by ring
  have hnat : 3 * (l * ⌊R⌋₊^40) ≤ m^2 := by exact_mod_cast htot.trans hsize
  have hfloor : 1 ≤ ⌊R⌋₊ := Nat.le_floor h₁
  have hle : l ≤ l * ⌊R⌋₊^40 := Nat.le_mul_of_pos_right _ (by positivity)
  have hm : 0 < m := by
    have hpos : 0 < l := (chosenCutLength_spec (v:=v) hR hb le_rfl).1
    have hsq : 0 < m^2 := by omega
    exact Nat.pos_of_ne_zero (fun e => by simp [e] at hsq)
  exact ⟨by omega,le_trans (show l * ⌊R⌋₊^40 ≤ m^2 by omega) (Nat.pow_le_pow_right hm hk),htot⟩
#print axioms chosenCutLength_side
end
end Q484.HeightGrid
