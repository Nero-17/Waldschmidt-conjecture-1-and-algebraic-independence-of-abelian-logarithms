import JActualAppChainExpense
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical

theorem recoveredNodeZero071 {s d t : ℕ} (f : ProbeImage)
    (hf : targetImages completeOrdinaryTargetsN6 f)
    (y : ExtendedSites s → ℝ × ℝ) (Q : OrdinarySystem (ExtendedSites s))
    (a : ℝ) (hn : ProbeNormal f.cost y Q a) (V : SiteTensor s d t)
    (h : V = 0 ∨ a = 0) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V = 0 := by
  by_cases hv : V = 0
  · obtain ⟨T,ht,b,g,hg⟩ := hf
    rw [hv, hg.value, ht.1.zero, mul_zero]
  · rw [hn.placed (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t) V hv,
      h.resolve_left hv, zero_mul]

theorem recoveredNodeBound071 {s d t : ℕ} (f : ProbeImage)
    (hf : targetImages completeOrdinaryTargetsN6 f)
    (y : ExtendedSites s → ℝ × ℝ) (Q : OrdinarySystem (ExtendedSites s))
    (a : ℝ) (hn : ProbeNormal f.cost y Q a) (V : SiteTensor s d t)
    (h : V = 0 ∨ a = 0) (w γ : ℝ) (hw : (t : ℝ) * γ / 2 ≤ w) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V ≤ w - t * γ / 2 := by
  rw [recoveredNodeZero071 f hf y Q a hn V h]
  exact sub_nonneg.mpr hw
end Q484.Spectral
