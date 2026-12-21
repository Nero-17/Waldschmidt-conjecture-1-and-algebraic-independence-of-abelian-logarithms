import Q484.FourierCut.JetScale
namespace Q484.FourierCut
open Filter Q484.Arch Q484.Scales

theorem threeGridDPrecisionN7 {m D : ℕ → ℕ} (h : PaperScale m D)
    {a s T : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hT : 0 ≤ T)
    {k : ℕ} (hk : 2 ≤ k) (d b : ℕ) :
    ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let P := precision a (m i) (D i)
      let bits := ⌈P * x ^ (s + T + (k : ℝ) + 70)⌉₊
      let L := ⌈P * x ^ (s + T + (k : ℝ) + 70 + ((b : ℝ)+1) + 1)⌉₊
      let η := (x ^ b)⁻¹
      let ρ := (x ^ ((b : ℝ)+1))⁻¹
      let K := (m i : ℝ)^16
      ∀ (H J : ℕ), (H : ℝ) ≤ P * x ^ s → J ≤ m i * ⌈x⌉₊ ^ (k + 65) →
        0 < L ∧ 0 < ⌊x⌋₊ ∧ L * ⌊x⌋₊ ^ 40 ≤ m i ^ k ∧ L ≤ m i ^ 2 ∧
        8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ L ∧
        (2 : ℝ) ^ H * (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ bits ∧
        bits ≤ bits ∧ J + d < bits := by
  filter_upwards [jet_chart_scale h ha hs hT (show 0 ≤ (b : ℝ)+1 by positivity) hk d 16 k,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    h.m_top.eventually (eventually_ge_atTop 1)] with i hi hx hm
  intro x P bits L η ρ K H J hH hJ
  have hx' : 1 ≤ x := hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx'
  have he : ρ ≤ η := by
    unfold ρ η
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity : 0 < x ^ b)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx' (by linarith)
  exact hi H J K η ρ hH hJ (one_le_pow₀ (by exact_mod_cast hm : 1 ≤ (m i : ℝ)))
    le_rfl he le_rfl

#print axioms threeGridDPrecisionN7
end Q484.FourierCut
