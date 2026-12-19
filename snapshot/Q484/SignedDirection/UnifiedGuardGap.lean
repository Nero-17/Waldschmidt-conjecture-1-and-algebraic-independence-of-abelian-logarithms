import Q484.Scales.Absorption
namespace Q484.JointCrystal
open Q484.Scales Filter

theorem unifiedGuardGap {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (k p : ℕ) (α : ℝ) {r δ : ℝ} (hδ : r+2 ≤ δ) :
    ∀ᶠ i in atTop,
    let P := precision α (seq i) (deg i)
    let R := smoothR (seq i)
    ∀ (t bits : ℕ) (gap : ℝ), 3 ≤ t → (t:ℝ) ≤ P*R^r → bits ≤ auxU k (seq i) →
      gap ≤ (2:ℝ)^(-(P*R^δ)) →
      gap ≤ (2:ℝ)^(-(P/2*R^δ) -
        (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(p:ℝ)+((t:ℝ)+t)*(p:ℝ))) := by
  filter_upwards [(smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 40),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop (p:ℝ)),
    (paper.U_R k 1 (show (0:ℝ)<1 by norm_num)).bound (by norm_num : (0:ℝ)<1)]
    with i hR hp hu
  intro P R t bits gap ht htop hb hg
  change 40 ≤ R at hR
  change (p:ℝ) ≤ R at hp
  have hR₀ : 0 < R := by linarith
  have hb' : (bits:ℝ) ≤ R := by
    refine (Nat.cast_le.mpr hb).trans ?_
    simpa only [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (smoothR_pos _).le,one_mul] using hu
  have ht' : (3:ℝ) ≤ t := by exact_mod_cast ht
  have ht₁ : (1:ℝ) ≤ t := by linarith
  have htR := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α:=ℝ) t)
  have hRt := le_mul_of_one_le_left hR₀.le ht₁
  have hbig : (t:ℝ)*R*40 ≤ P*R^δ := by
    calc
      _ ≤ (t:ℝ)*R*R := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = (t:ℝ)*R^2 := by ring
      _ ≤ P*R^r*R^2 := mul_le_mul_of_nonneg_right htop (by positivity)
      _ = P*R^(r+2) := by rw [Real.rpow_add hR₀,Real.rpow_two,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by linarith) hδ) (by unfold P precision; positivity)
  refine hg.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [htR,hRt,hbig,ht',hb',hp,
    mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (α:=ℝ) t),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) t)]

#print axioms unifiedGuardGap
end Q484.JointCrystal
