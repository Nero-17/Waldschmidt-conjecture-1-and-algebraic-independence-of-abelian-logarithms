import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Choose

namespace Q484.N3Flux

/-- The empty box has threshold zero. -/
theorem boxMax {ι : Type*} (box : Finset ι) (threshold : ι → ℕ)
    (n : ℕ) (hn : box.sup threshold ≤ n) :
    ∀ i ∈ box, threshold i ≤ n := by
  intro i hi
  exact le_trans (Finset.le_sup (f := threshold) hi) hn

/-- A finite family of tests on already chosen spaces has one level bound.
The tests may themselves quantify over every node at that level. -/
theorem commonBoxThreshold {ι : Type*} (box : Finset ι) (test : ι → ℕ → Prop)
    (h : ∀ i ∈ box, ∃ N : ℕ, ∀ n ≥ N, test i n) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ box, test i n := by
  classical
  have total : ∀ i, ∃ N : ℕ, ∀ n ≥ N, i ∈ box → test i n := by
    intro i
    by_cases hi : i ∈ box
    · obtain ⟨N, hN⟩ := h i hi
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun _ _ hi' => (hi hi').elim⟩
  choose threshold valid using total
  exact ⟨box.sup threshold, fun n hn i hi =>
    valid i n (boxMax box threshold n hn i hi) hi⟩

/-- The spaces can vary with the level and the node, while the same
choice works for all precision exponents in the prescribed finite box. -/
theorem commonBoxSpaces {ι : Type*} {Node : ℕ → Type*}
    {Space : (n : ℕ) → Node n → Type*} (box : Finset ι)
    (W : ∀ n j, Space n j)
    (test : ι → ∀ n j, Space n j → Prop)
    (h : ∀ i ∈ box, ∃ N : ℕ, ∀ n ≥ N, ∀ j, test i n j (W n j)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j, ∀ i ∈ box, test i n j (W n j) := by
  obtain ⟨N, hN⟩ := commonBoxThreshold box
    (fun i n => ∀ j, test i n j (W n j)) h
  exact ⟨N, fun n hn j i hi => hN n hn i hi j⟩

end Q484.N3Flux
