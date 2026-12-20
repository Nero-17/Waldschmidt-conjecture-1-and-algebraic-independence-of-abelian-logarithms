import Q484.Scales.Paper
import Q484.MixedSlots.ThreeShiftDiagonalN6

namespace Q484.MixedSlots
open Q484.Main Q484.Scales Filter
open scoped Classical

theorem threeShiftScaleSampleN6 {m D : ℕ → ℕ} (h : PaperScale m D)
    {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    ∀ᶠ i in atTop, let p := ⌈(smoothR (m i))^31⌉₊
      p^2 ≤ (m i)^k ∧ ∀ [NeZero ((m i)^k)],
      ∃ sample : Finset (Fin d → ZMod ((m i)^k)),
        sample.Nonempty ∧ sample.card = p^2 ∧ (smoothR (m i))^31 ≤ (p:ℝ) ∧
        ∀ (bad : Finset (Fin d → ZMod ((m i)^k))) (cover : Finset (Fin d × ZMod ((m i)^k))),
          (∀ y ∈ bad, ∃ a ∈ cover, y a.1 = a.2) →
          ∀ x : Fin d → ZMod ((m i)^k), (sample.filter fun y => x+y ∈ bad).card ≤ cover.card := by
  have he := exp_little (F := fun i => smoothR (m i)) (G := fun i => (m i:ℝ))
    (Eventually.of_forall fun _ => smoothR_pos _)
    (tendsto_natCast_atTop_atTop.comp h.m_top) (h.log_R.trans h.log_D)
    ((62:ℕ):ℝ) (show 0 < (k:ℝ) by positivity)
  filter_upwards [(smooth_top.comp h.m_top).eventually (eventually_gt_atTop 1),
    he.def (show (0:ℝ) < 1/4 by norm_num)] with i hr he'
  change 1 < smoothR (m i) at hr
  have h1 : 1 ≤ (smoothR (m i))^31 := one_le_pow₀ hr.le
  simp only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (smoothR_pos (m i)).le 62),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (m i) : (0:ℝ) ≤ _) k)] at he'
  intro p
  have hu : (p:ℝ) ≤ 2*(smoothR (m i))^31 := by
    have hc : (p:ℝ) < (smoothR (m i))^31 + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hN : p^2 ≤ (m i)^k := by
    have hh : (p:ℝ)^2 ≤ (m i:ℝ)^k := calc
      _ ≤ (2*(smoothR (m i))^31)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2
      _ = 4*(smoothR (m i))^62 := by ring
      _ ≤ _ := by linarith
    exact_mod_cast hh
  refine ⟨hN,?_⟩
  intro nz
  have hlo : (smoothR (m i))^31 ≤ (p:ℝ) := Nat.le_ceil _
  have hp : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one (h1.trans hlo))
  obtain ⟨s,hs,hc,ha⟩ := threeShiftDiagonalN6 hd hp hN
  exact ⟨s,hs,hc,hlo,ha⟩

#print axioms threeShiftScaleSampleN6
end Q484.MixedSlots
