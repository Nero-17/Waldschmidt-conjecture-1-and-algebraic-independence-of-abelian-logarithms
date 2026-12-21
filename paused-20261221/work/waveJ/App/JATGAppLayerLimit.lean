import JATGAppDigits

namespace Q484.Perimeter.Digits1513
open Real

theorem shiftedLayer {N : ℕ} (F : Finset ℕ) (sub : F ⊆ Finset.range N)
    (free : ThreeAPFree (F : Set ℕ)) :
    (F.image Nat.succ).card = F.card ∧ F.image Nat.succ ⊆ Finset.Icc 1 N ∧
      ThreeAPFree (↑(F.image Nat.succ) : Set ℕ) := by
  refine ⟨Finset.card_image_of_injective _ Nat.succ_injective, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (sub hi)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a ha b hb c hc e
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
    exact congrArg Nat.succ (free hi hj hk (by omega))

theorem layerLog (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (h : d^d ≤ (1 + d*(d-1)^2)*m) :
    ((d : ℝ) - 3) * log d ≤ log m := by
  have hc : 1 + d*(d-1)^2 ≤ d^3 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + k - 1 = k + 1 by omega]
    nlinarith [Nat.zero_le k, Nat.zero_le (k^2)]
  have hn := h.trans (Nat.mul_le_mul_right m hc)
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : (d:ℝ)^d ≤ (d:ℝ)^3 * m := by exact_mod_cast hn
  have hh := Real.log_le_log (pow_pos hd' d) hr
  rw [Real.log_mul (pow_pos hd' 3).ne' hm'.ne', Real.log_pow, Real.log_pow] at hh
  norm_num at hh
  linarith

theorem layerExponent (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d : ℕ, D ≤ d → ∀ m : ℕ, 0 < m →
      d^d ≤ (1 + d*(d-1)^2)*m →
      (↑(4*(2*d)^d : ℕ) : ℝ) ^ (1-ε) ≤ (m:ℝ) ∧
      (2-ε)*log (↑(4*(2*d)^d : ℕ)) ≤ log (↑(2*(2*d)^d*m : ℕ)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max (6/ε) (exp (6*log 2/ε)))
  refine ⟨max D 2, le_max_right _ _, ?_⟩
  intro d hd m hm h
  obtain ⟨hdD,hd2⟩ := max_le_iff.mp hd
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd2
  have hd0 : (0:ℝ) < d := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ht := hD.trans_le (Nat.cast_le.mpr hdD)
  have ha := (div_lt_iff₀ he).mp (max_lt_iff.mp ht).1
  have hb := (div_lt_iff₀ he).mp ((Real.lt_log_iff_exp_lt hd0).mpr (max_lt_iff.mp ht).2)
  have hl := Real.log_pos (by linarith : (1:ℝ) < d)
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
  have hN : log (↑(4*(2*d)^d : ℕ)) = 2*log 2 + (d:ℝ)*(log 2 + log d) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), h4, Real.log_pow,
      Real.log_mul (by norm_num) hd0.ne']
  have hM : log (↑(2*(2*d)^d*m : ℕ)) =
      log 2 + (d:ℝ)*(log 2 + log d) + log m := by
    push_cast
    rw [Real.log_mul (by positivity) hm0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) hd0.ne']
  have loss : 3*log d + 3*(d:ℝ)*log 2 ≤ ε * log (↑(4*(2*d)^d : ℕ)) := by
    rw [hN]
    linarith only [mul_lt_mul_of_pos_right ha hl, mul_lt_mul_of_pos_right hb hd0,
      mul_pos he hp, mul_pos he (mul_pos hd0 hp)]
  have hsum := layerLog d m hd2 hm h
  have ha' := mul_le_mul_of_nonneg_right h2 hp.le
  rw [hN] at loss
  constructor
  · rw [Real.rpow_def_of_pos (by positivity), ← Real.le_log_iff_exp_le hm0, hN]
    linarith only [loss,hsum,ha',hp]
  · rw [hN,hM]
    linarith only [loss,hsum,ha',hp]

theorem triangleLayerLimit {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {Δ : Set (ℝ × ℝ) → ℝ} (G : Scalar.WholePlane 𝕜 Δ) (diag : G.diagonals)
    {a b x : ℝ × ℝ} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hp : 0 < Δ {a,b,x}) :
    2 * Δ {a,b,x} ≤ Δ {a,b} + Δ {a,x} + Δ {b,x} := by
  by_contra! hg
  let ε := (2 * Δ {a,b,x} - (Δ {a,b} + Δ {a,x} + Δ {b,x})) / (2 * Δ {a,b,x})
  have he : 0 < ε := div_pos (sub_pos.mpr hg) (by positivity)
  have heq : ε * (2 * Δ {a,b,x}) =
      2 * Δ {a,b,x} - (Δ {a,b} + Δ {a,x} + Δ {b,x}) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨d,hd,hd'⟩ := layerExponent ε he
  have hd0 : 0 < d := by omega
  obtain ⟨m,hm,hs,hp'⟩ := layerPrice G diag hab hax hbx hp d hd0
  have hbound := (mul_le_mul_of_nonneg_right (hd' d le_rfl m hm hs).2 hp.le).trans hp'
  have hN : 1 < 4*(2*d)^d := by
    have : 0 < (2*d)^d := by positivity
    omega
  have hl := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < ↑(4*(2*d)^d : ℕ))
  have hs' : Δ {a,b} + Δ {a,x} + Δ {b,x} < (2-ε)*Δ {a,b,x} := by
    linarith only [heq,hg]
  linarith only [hbound, mul_lt_mul_of_pos_left hs' hl]

end Q484.Perimeter.Digits1513
