import JPAppDiameter
import Q484.Spectral.OrdinaryEnvelope

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

theorem siteDiameter_eq_pair_sup25 {S : Type} [Fintype S] [Nonempty S]
    (p : S → ℝ × ℝ) :
    siteDiameter p = (Finset.univ : Finset (S × S)).sup' Finset.univ_nonempty
      (fun z => cartesianLength (p z.1) (p z.2)) := by
  apply le_antisymm
  · unfold siteDiameter
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨z, rfl⟩
    exact Finset.le_sup' (fun z : S × S => cartesianLength (p z.1) (p z.2))
      (Finset.mem_univ z)
  · apply Finset.sup'_le
    intro z _
    exact length_le_siteDiameter p z.1 z.2

theorem siteDiameter_span25 {U S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) {L : ℝ} (tree : TreeSpan x Set.univ L) :
    siteDiameter p ≤ L := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    letI := h
    simpa [siteDiameter, Set.range_eq_empty, Real.sSup_empty] using tree.nonneg
  | inr h =>
    letI := h
    rw [siteDiameter_eq_pair_sup25]
    simpa using (span_pair_error25 p e x he tree
      (ρ := 1) (logD := 1) zero_le_one zero_le_one)

theorem uniform_network_span_error25 {U S : Type} [Fintype S]
    (p : S → ℝ × ℝ) (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) {L : ℝ} (tree : TreeSpan x Set.univ L)
    (D : S → Type) [∀ i, Fintype (D i)]
    {w M ρ residual : ℝ} (hρ : 0 ≤ ρ)
    (bound : w ≤ M + ρ * (siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
      residual) :
    w ≤ M + ρ * (L * (log (Fintype.card (∀ i, D i)) / log 2)) + residual := by
  have hlog : 0 ≤ log (Fintype.card (∀ i, D i)) := by
    by_cases h : Fintype.card (∀ i, D i) = 0
    · simp [h]
    · apply Real.log_nonneg
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact bound.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (siteDiameter_span25 p e x he tree)
      (div_nonneg hlog (Real.log_nonneg (by norm_num)))) hρ)) le_rfl)

end Q484.Crystal.NeroFirstCopy
