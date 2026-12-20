import Q484.Perimeter.Uniform
import Q484.Tensor.ProbeNormalSelector

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- The same tree pays for the interpolation sum in every contracted image. -/
theorem normal_round_overhead {S : Type} [Fintype S] [Nontrivial S] (p : S → ℝ × ℝ)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {L : ℝ} (tree : TreeSpan p Set.univ L)
    (J : Type) [Fintype J] [Nonempty J] {overhead : ℝ}
    (price : L * (log (Fintype.card J) / log 2) ≤ overhead)
    (f : ProbeImage) (hf : targetImages targets f) {Q : Q484.Spectral.OrdinarySystem S}
    {t : ℝ} (normal : ProbeNormal f.cost p Q t) :
    t ≤ L ∧ t * (log (Fintype.card J) / log 2) ≤ overhead := by
  have net := uniform_network_law targets ord (fun T ht => (ext T ht).extension) terminal
  have ht : t ≤ L := (normal.selector rfl).le.trans (uniform_tree_sites net f hf p tree)
  have one : (1 : ℝ) ≤ Fintype.card J := by
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  exact ⟨ht, (mul_le_mul_of_nonneg_right ht
    (div_nonneg (log_nonneg one) (log_nonneg (by norm_num)))).trans price⟩

#print axioms normal_round_overhead
end Q484.Unnumbered20
