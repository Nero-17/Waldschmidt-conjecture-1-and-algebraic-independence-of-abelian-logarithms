import Q484.Upper.NodeSelectionScale
import Q484.Compression.CosetPowerScale

namespace Q484.MovingCompare
open Q484.Compression Q484.Scales Filter

theorem actualMatrixSizes {m D : ℕ → ℕ} (scale : PaperScale m D)
    (k d : ℕ) (a C c z : ℝ) (hc : 0 < c) (hz : 1 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let β := Fin ⌈X (m i)^3⌉₊
      let κ := ↥(allSelections (Fin k) (β × Fin d))
      (Fintype.card κ : ℝ) ≤ R^c ∧
      (Fintype.card κ : ℝ) ≤ (2:ℝ)^(R^z) ∧
      ∀ U : Fin k → ℕ,
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^(2*a) * R^C) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2:ℝ)^(R^z) ∧
        ((m i ^ k : ℕ) : ℝ) ≤ (2:ℝ)^(R^z) := by
  filter_upwards [Q484.Upper.nodeSelectionScale scale (Fin d) k hc (zero_lt_one.trans_le hz),
    coset_power_scale scale k (2*a) C z hz] with i hs hu
  exact ⟨hs.1, hs.2, hu⟩

end Q484.MovingCompare
