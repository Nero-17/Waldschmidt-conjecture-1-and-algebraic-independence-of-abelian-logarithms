import Q484.Scales.UpperEnvelope
import Q484.Division.Bounds

namespace Q484.HeightGrid
open Q484.Scales Filter
set_option maxHeartbeats 2000000

theorem stationTracePrice {seq Δ : ℕ → ℕ} (h : PaperScale seq Δ)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (c : ℝ) (eF : ℕ) (BF : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    let D := (m:ℝ)*((eF:ℝ)+1)
    ∀ {F : Type} [Field F] [NumberField F] {W : ℝ},
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
      W ≤ (m:ℝ)*smoothR m^c →
      (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2:ℝ)^D ∧
      D + W*t + (u:ℝ)^399 + 1 ≤ upperQ α m (Δ i) := by
  have hp : 0 < α/2 := by linarith
  filter_upwards [h.m_top.eventually (eventually_gt_atTop 0),
    h.D_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp h.m_top).eventually (eventually_ge_atTop BF),
    h.upper_envelope hk ha c, h.threshold hp (4*((eF:ℝ)+1)),
    h.absorb k 4 (↑(399 : ℕ)) 0 hp] with i hm hd hb env hF h399
  intro m u t D F _ _ W hf hw
  change BF ≤ (m:ℝ) at hb
  constructor
  · rw [AlgHom.card]
    have h₂ : (m:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n:=m)).le
    have he : ((2:ℝ)^m)^(eF+1) = (2:ℝ)^D := by
      rw [← pow_mul, ← Real.rpow_natCast]; simp [D] 
    refine ((le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg F)).trans hf).trans ?_
    rw [← he]
    refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_left₀ (by positivity) h₂ _
  · obtain ⟨_,h12,_,_,_,hq⟩ := env
    have hq₀ := (upperQ_bounds hm hd h12).1
    have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    simp only [Real.rpow_natCast, Real.rpow_zero, mul_one] at h399
    have hf₁ := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg (α:=ℝ) m)
    have hf₂ := h399.trans (le_mul_of_one_le_left (by linarith only [h12]) hm₁)
    have hf₃ := mul_le_mul_of_nonneg_right hw (pow_nonneg (Nat.cast_nonneg (α:=ℝ) u) 100)
    have hn := Real.rpow_nonneg (smoothR_pos m).le c
    have hw₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hn
    dsimp only [D,t,u,m] at *
    push_cast
    linarith only [hf₁,hf₂,hf₃,hq,hq₀,hw₀,pow_nonneg (Nat.cast_nonneg (α:=ℝ) (auxU k (seq i))) 350,
      mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg (α:=ℝ) (seq i)),hm₁]

end Q484.HeightGrid
