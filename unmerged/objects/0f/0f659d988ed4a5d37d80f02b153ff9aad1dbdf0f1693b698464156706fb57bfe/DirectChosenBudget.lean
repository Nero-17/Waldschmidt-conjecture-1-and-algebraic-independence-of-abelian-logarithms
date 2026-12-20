import Q484.Main.WordFieldSize
import Q484.HeightGrid.DenominatorScale
import Q484.SignedFull.DirectSampledBudget

namespace Q484.Signed.Direct
open Q484.Scales Q484.HeightGrid Filter
set_option maxHeartbeats 2400000

private theorem lcmProduct (m n : ℕ) : Nat.lcm m n ≤ m*n := by
  by_cases h : m*n = 0
  · rcases Nat.mul_eq_zero.mp h with h|h <;> simp [h]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

theorem sampledBase_product (a dw dc dz dout din : ℕ) :
    sampledBase a dw dc dz dout din ≤ a*dw*dc*(dz*(dout*din)) := by
  unfold sampledBase
  refine (lcmProduct _ _).trans (Nat.mul_le_mul ?_ ?_)
  · exact (lcmProduct _ _).trans (Nat.mul_le_mul_right _ (lcmProduct _ _))
  · exact (lcmProduct _ _).trans (Nat.mul_le_mul_left _ (lcmProduct _ _))

theorem chosen_field_den_budget {m D : ℕ → ℕ} (s : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) (e : ℕ) (B : ℝ) :
    ∀ᶠ i in atTop,
    let U := (auxU k (m i) : ℝ)
    let W := (m i : ℝ) * smoothR (m i)^C
    ∀ (F : Type) [Field F] [NumberField F],
    (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B*(m i:ℝ)^e →
    ∀ (t factor degree jet cap : ℕ) (charge : ℝ),
    (upperQ a (m i) (D i) : ℝ) ≤ charge/3 →
    (t:ℝ) ≤ U^100 → (2*(degree:ℝ)+3*(jet:ℝ)+1) ≤ 5*W →
    Real.logb 2 (cap:ℝ) ≤ U →
    Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3 ∧
    (t:ℝ) * (jetLength factor 0 degree jet * Real.logb 2 (cap : ℝ)) ≤ charge / 3 := by
  filter_upwards [Q484.Main.word_field_size s hk e B, s.upper_envelope hk ha C,
    s.m_top.eventually (eventually_gt_atTop 0), s.D_top.eventually (eventually_gt_atTop 0)]
    with i field env hm hd
  intro U W F _ _ hf t factor degree jet cap charge hq ht hj hc
  obtain ⟨hu,h12,h4,_,hgrid,_⟩ := env
  have hq' := (upperQ_bounds hm hd h12).1.trans hq
  have hu₁ : 1 ≤ U := by change 8 ≤ U at hu; linarith
  have hW : 0 ≤ W := by linarith only [hj,Nat.cast_nonneg (α:=ℝ) degree,Nat.cast_nonneg (α:=ℝ) jet]
  constructor
  · refine (field F hf).2.trans (le_trans ?_ hq')
    have hp : U ≤ U^102 := by simpa using pow_le_pow_right₀ hu₁ (show 1 ≤ 102 by decide)
    have hm' : 1 ≤ (m i : ℝ) := by exact_mod_cast hm
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hm')
    change 4*U^102 ≤ _ at h4
    linarith only [hp,h4,hu₁]
  · have hlen : (jetLength factor 0 degree jet : ℝ) ≤ 5*W := by
      unfold jetLength
      push_cast
      linarith only [hj]
    have hu₀ := zero_le_one.trans hu₁
    have hle := (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (jetLength factor 0 degree jet))).trans
      (mul_le_mul_of_nonneg_right hlen hu₀)
    refine (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg t)).trans
      ((mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_)
    rw [show U^100 * (5*W*U) = 5*U^101*W by ring]
    exact hgrid.trans hq'

#print axioms chosen_field_den_budget
#print axioms sampledBase_product
end Q484.Signed.Direct
