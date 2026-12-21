import JXShiftJoint
import JActualGridNextU08
namespace Q484.Main
open Finset
theorem actual_sample_frequency_cost
    {Frequency G Place Row Index : Type} [Fintype Frequency] [Fintype G] [DecidableEq G]
    [Fintype Place] [DecidableEq Index] {m k : ℕ}
    (B : Frequency → Fin m → Finset G) (M : Frequency → ℕ)
    (hB : ∀ i j, (B i j).card ≤ M i)
    (htotal : (∑ i, m * M i ^ k) < Fintype.card G ^ k)
    (g : ℕ) (indices : Finset Index)
    (weight : Place → ℝ) (hw : ∀ v, 0 ≤ weight v)
    (cost : (Fin k → G) → Finset Index → Place → ℝ)
    (proximity : (Fin k → G) → Row → Place → Index → ℝ)
    (budget : ℝ)
    (cert : ∀ s, (∀ i j, s ∉ JXShiftSampling.badSamples (B i j) k) →
      ∀ u ∈ indices.powersetCard (g+1),
        (∀ v, 0 ≤ cost s u v) ∧
        (∑ v, weight v * cost s u v) ≤ budget ∧
        ∀ x v, ∃ i ∈ u, proximity s x v i ≤ cost s u v) :
    ∃ s, (∀ i j, s ∉ JXShiftSampling.badSamples (B i j) k) ∧ ∃ B : Place → ℝ,
      (∑ v, weight v * B v) ≤
        ((indices.powersetCard (g+1)).card : ℝ) * budget ∧
      ∀ x v, (indices.filter (fun i => B v < proximity s x v i)).card ≤ g := by
  classical
  let bad : Frequency × Fin m → Finset (Fin k → G) :=
    fun t => JXShiftSampling.badSamples (B t.1 t.2) k
  have hbudget : ∀ i, (univ.biUnion fun j => bad (i,j)).card ≤ m * M i ^ k := by
    intro i
    exact JXShiftSampling.union_le (k := k) (B i) (hB i)
  have ht : (∑ i, m * M i ^ k) < Fintype.card (Fin k → G) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using htotal
  exact actual_frequency_shift_bound bad (fun i => m * M i ^ k) hbudget ht
    g indices weight hw cost proximity budget cert
end Q484.Main
