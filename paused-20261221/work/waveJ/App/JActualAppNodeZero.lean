import JActualAppChainExpense
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
theorem actualNodeZero29 {s d t : ℕ} (f : ProbeImage)
    (hf : targetImages completeOrdinaryTargetsN6 f)
    (y : ExtendedSites s → ℝ × ℝ) (Q : OrdinarySystem (ExtendedSites s))
    (a : ℝ) (hn : ProbeNormal f.cost y Q a) (V : SiteTensor s d t)
    (h : V = 0 ∨ a = 0) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V = 0 := by
  by_cases hv : V = 0
  · subst V
    obtain ⟨T,ht,b,g,hg⟩ := hf
    rw [hg.value, ht.1.zero, mul_zero]
  · have ha := h.resolve_left hv
    rw [actualChainPlaced29 f y Q a hn V hv, ha, zero_mul]
#print axioms actualNodeZero29
end Q484.Spectral
