import Q484.HeightFull.ChosenGridMass
namespace Q484.HeightGrid
set_option maxHeartbeats 1200000
noncomputable section

def jointArchBits (V : Type) [Fintype V] (Y D L T : ℕ) (B Z : ℝ) : ℝ :=
  max D (Real.logb 2 (max 1 (Y:ℝ)) +
    (Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2) * Fintype.card V) +
      max (Real.logb 2 (max 1 B) + Real.logb 2 ((D:ℝ)+1) * L)
        (Real.logb 2 Z * T)))

theorem jointArchBits_bound (V : Type) [Fintype V] (Y D L T : ℕ) {B Z : ℝ}
    (hB : 0 ≤ B) (hZ : 0 < Z) :
    (D:ℝ) ≤ jointArchBits V Y D L T B Z ∧
    (Y:ℝ) * (gridMassFactor V D * max (B * ((D+1:ℕ):ℝ)^L) (Z ^ T)) ≤
      (2:ℝ)^jointArchBits V Y D L T B Z := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have h (A : ℝ) (ha : 0 < A) := Real.rpow_logb h2 (by norm_num) ha
  have hg : gridMassFactor V D =
      (2:ℝ)^(Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2) * Fintype.card V)) := by
    rw [← mul_assoc, Real.rpow_mul_natCast h2.le, mul_add, Real.rpow_add h2,
      Real.rpow_mul_natCast h2.le, h _ (by positivity), Real.rpow_mul h2.le, h _ (by positivity),
      Real.rpow_two, pow_two, mul_pow, mul_pow]
    unfold gridMassFactor
    rw [add_comm 1 (D:ℝ)]
    ring
  unfold jointArchBits
  refine ⟨le_max_left _ _,le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (le_max_right _ _))⟩
  rw [Real.rpow_add h2, Real.rpow_add h2, ← hg, h _ (zero_lt_one.trans_le (le_max_left ..))]
  refine mul_le_mul (le_max_right ..) (mul_le_mul_of_nonneg_left (max_le ?_ ?_)
    (by unfold gridMassFactor; positivity)) (by unfold gridMassFactor; positivity) (by positivity)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_max_left ..))
    rw [Real.rpow_add h2, Real.rpow_mul_natCast h2.le, h _ (by positivity),
      h _ (by positivity), Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_max_right ..))
    rw [Real.rpow_mul_natCast h2.le, h _ hZ]

theorem jointArchBits_scale (V : Type) [Fintype V] (Y D L T m Δ e : ℕ) (B Z R c u : ℝ)
    (hR : 2 ≤ R) (hu : 0 ≤ u)
    (hY : Real.logb 2 (max 1 (Y:ℝ)) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hD : (D:ℝ)+2 ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hL : L ≤ D) (hT : (T:ℝ) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hB : Real.logb 2 (max 1 B) ≤ (m:ℝ)*Δ^(2*e)*R^c)
    (hZ : Real.logb 2 Z ≤ R^u)
    (hlog : Real.logb 2 ((D:ℝ)+1) ≤ R^u)
    (hV : (Fintype.card V:ℝ) ≤ R^u) :
    jointArchBits V Y D L T B Z ≤ (m:ℝ)*Δ^(2*e)*R^(c+u+u+2) := by
  let A := (m:ℝ)*Δ^(2*e)*R^c
  have hR₀ : 0 < R := by linarith
  have hp : 1 ≤ R^u := Real.one_le_rpow (by linarith) hu
  have hA : 0 ≤ A := by unfold A; positivity
  have h₁ : A ≤ A*R^u := le_mul_of_one_le_right hA hp
  have h₂ : A*R^u ≤ A*R^u*R^u := le_mul_of_one_le_right (by positivity) hp
  have h₃ : Real.logb 2 ((D:ℝ)+1) * (((D:ℝ)+2)*Fintype.card V) ≤ A*R^u*R^u := by
    rw [mul_comm _ (((D:ℝ)+2)*Fintype.card V)]
    exact mul_le_mul (mul_le_mul hD hV (by positivity) (by positivity)) hlog
      (Real.logb_nonneg (by norm_num) (by simp)) (by positivity)
  have h₄ : Real.logb 2 ((D:ℝ)+1) * L ≤ A*R^u := by
    rw [mul_comm]
    have hl : (L:ℝ) ≤ A := (show (L:ℝ) ≤ D from by exact_mod_cast hL).trans
      ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans hD)
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hl (by positivity))
  have h₅ : Real.logb 2 Z * T ≤ A*R^u := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hZ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hT (by positivity))
  rw [Real.rpow_add hR₀,Real.rpow_add hR₀,Real.rpow_add hR₀,Real.rpow_two,
    ← mul_assoc,← mul_assoc,← mul_assoc]
  change _ ≤ A*R^u*R^u*R^2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ R^2 by nlinarith) (by positivity))
  change (D:ℝ)+2 ≤ A at hD
  change _ ≤ A at hY hB
  unfold jointArchBits
  apply max_le
  · linarith only [hD,h₁,h₂,Nat.cast_nonneg (α:=ℝ) D]
  · rw [add_max,add_max]
    apply max_le <;> linarith only [hY,h₃,hB,h₄,h₅,h₁,h₂,hA]

#print axioms jointArchBits_scale
theorem jointRightBits (s t fixed D J₀ registers : ℕ) (C₀ : ℝ) :
    Real.logb 2 (1 + (s:ℝ) * t * max 1 (C₀ * ((D+1:ℕ):ℝ)^fixed) *
      (1 + J₀ : ℝ)^registers) ≤
    1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((D:ℝ)+1)*fixed) +
      Real.logb 2 (1+(J₀:ℝ))*registers := by
  have h2 : (0:ℝ) < 2 := by norm_num
  have h (A : ℝ) (ha : 0 < A) := Real.rpow_logb h2 (by norm_num) ha
  have hd : 1 ≤ ((D:ℝ)+1)^fixed := one_le_pow₀ (by simp)
  have hj : 1 ≤ (1+(J₀:ℝ))^registers := one_le_pow₀ (by simp)
  have hb := one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) C₀) hd
  have hp := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (le_max_left (1:ℝ) (s:ℝ)) (le_max_left (1:ℝ) (t:ℝ))) hb) hj
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mpr
  simp only [Real.rpow_add h2,Real.rpow_one,Real.rpow_mul_natCast h2.le]
  rw [h _ (by positivity), h _ (by positivity), h _ (by positivity), h _ (by positivity),
    h _ (by positivity), Nat.cast_add,Nat.cast_one]
  let P := max 1 (s:ℝ) * max 1 (t:ℝ) * (max 1 C₀ * ((D:ℝ)+1)^fixed) * (1+(J₀:ℝ))^registers
  refine le_trans (b:=P+P) (add_le_add hp ?_) (le_of_eq (by unfold P; ring))
  unfold P
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by positivity)
  · exact mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (by positivity)
  · exact max_le hb (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

#print axioms jointRightBits
#print axioms jointArchBits_bound
end
end Q484.HeightGrid
