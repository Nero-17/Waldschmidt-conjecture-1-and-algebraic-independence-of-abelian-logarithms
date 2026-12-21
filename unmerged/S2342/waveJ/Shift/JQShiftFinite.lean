import JPShiftLocalValue
import U08CommonShift

namespace Q484.Main
open Finset

/-- Line 922. The ultrametric estimate pays no term-count factor.
The same weighted costs apply at every translated point. -/
theorem common_shift_finite_places
    {Sample Test Place Row Index J : Type}
    [Fintype Sample] [DecidableEq Sample] [Fintype Test] [Fintype Place] [DecidableEq Index]
    (K : Place → Type) [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    (bad : Test → Finset Sample) (small : (∑ t, (bad t).card) < Fintype.card Sample)
    (g : ℕ) (indices : Finset Index) (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : Sample → Finset Index → Place → ℝ) (c : Place → ℝ)
    (proximity : Sample → Row → Place → Index → ℝ)
    (budget auxBudget : ℝ) (hc : ∀ v, 0 ≤ c v)
    (haux : (∑ v, weight v * c v) ≤ auxBudget)
    (cert : ∀ s, (∀ t, s ∉ bad t) → ∀ u ∈ indices.powersetCard (g+1),
      (∀ v, 0 ≤ cost s u v) ∧ (∑ v, weight v * cost s u v) ≤ budget ∧
      ∀ x v, ∃ (terms : Finset J) (index : J → Index) (a aux value : J → K v),
        (∀ j ∈ terms, index j ∈ u) ∧
        (∑ j ∈ terms, a j * aux j * value j) = 1 ∧
        (∀ j ∈ terms, ‖a j‖ ≤ (2 : ℝ) ^ cost s u v) ∧
        (∀ j ∈ terms, ‖aux j‖ ≤ (2 : ℝ) ^ c v) ∧
        (∀ j ∈ terms, ‖value j‖ ≤ (2 : ℝ) ^ (-proximity s x v (index j)))) :
    ∃ s, (∀ t, s ∉ bad t) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤ ((indices.powersetCard (g+1)).card : ℝ) * (budget+auxBudget) ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  apply common_shift_weighted_bound bad small g indices weight hw
    (fun s u v => cost s u v + c v) proximity (budget + auxBudget)
  intro s hs u hu
  obtain ⟨hn, hb, h⟩ := cert s hs u hu
  refine ⟨fun v => add_nonneg (hn v) (hc v), ?_, ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib]
    exact add_le_add hb haux
  · intro x v
    obtain ⟨terms, index, a, aux, value, hi, he, ha, hu', hv⟩ := h x v
    exact shift_local_value terms u index hi a aux value he (cost s u v)
      (c v) (proximity s x v) ha hu' hv
end Q484.Main
#print axioms Q484.Main.common_shift_finite_places
