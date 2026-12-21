import JPAppDiameter
import Q484.Spectral.IncidentProduct
import Q484.Spectral.OrdinaryEnvelope

namespace Q484.Spectral
open Q484.Crystal.NeroFirstCopy Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical
set_option synthInstance.maxSize 4096

theorem chainDiameter1943 {s d t : ℕ} {U γ : ℝ} (hd : 0 < d)
    (hs : (s : ℝ) ≤ U) (hlog : log d / log 2 ≤ U)
    (ht : (t : ℝ) = U^100) (hγ : γ ≤ 1/2)
    {T : Type} [Fintype T] (p : ChainSites s → ℝ × ℝ)
    (inc : ChainSites s ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (tree : TreeSpan y Set.univ (1+2*γ)) :
    siteDiameter p * (log (Fintype.card (∀ j, siteBasis s d t j)) / log 2)
      ≤ 10 * U^101 := by
  have hdiam : siteDiameter p ≤ 2 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨⟨i,j⟩, rfl⟩
    have h := tree_span_distance25 tree (inc i) (Set.mem_univ _) (inc j) (Set.mem_univ _)
    rw [hy, hy] at h
    exact h.trans (by linarith)
  rw [← Fintype.card_congr (groupLegs s d t), log_chainEntries s d t hd]
  have hn : 0 ≤ log (d : ℝ) / log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d from hd)))
      (Real.log_nonneg (by norm_num))
  calc
    _ ≤ 2 * ((t : ℝ) * (3 * s + 2 * (log d / log 2))) :=
      mul_le_mul_of_nonneg_right hdiam (by positivity)
    _ ≤ 2 * ((t : ℝ) * (5 * U)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith) (Nat.cast_nonneg _)) (by norm_num)
    _ = _ := by rw [ht]; ring

#print axioms chainDiameter1943
end Q484.Spectral
