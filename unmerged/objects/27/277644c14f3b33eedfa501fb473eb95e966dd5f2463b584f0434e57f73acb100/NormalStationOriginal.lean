import Q484.Unnumbered20.NormalExtend
import Q484.Spectral.TargetGeometry

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

theorem normal_station_original {s d t : ℕ} {U a base : ℝ}
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    {G : OrdinarySystem (ChainSites s)}
    (normal : ProbeNormal f.cost (chainPosition s U) G a)
    (V : SiteTensor s d t) (hb : 0 ≤ base)
    (upper : ∀ (E : OrdinarySystem (ExtendedSites s)) (b : ℝ),
      ProbeNormal f.cost (extendedPosition s U) E b → 0 < b →
      E.value (extendedBasis s d t) (extendTensor V) ≤ exp (base * log 2 / b)) :
    a * (log (G.value (siteBasis s d t) V) / log 2) ≤ base := by
  obtain ⟨E,b,full⟩ := (targetGeometry targets ord).normal f hf (ExtendedSites s)
    (extendedPosition s U)
  rw [normal_extended_price normal full V]
  rcases full.nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact hb
  rcases (E.nonneg (extendedBasis s d t) (extendTensor V)).eq_or_lt with hz | hv
  · rw [← hz, log_zero, zero_div, mul_zero]
    exact hb
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [← mul_div_assoc, div_le_iff₀ h2, mul_comm b]
  exact (le_div_iff₀ hpos).mp (by simpa only [log_exp] using log_le_log hv (upper E b full hpos))

#print axioms normal_station_original
end Q484.Unnumbered20
