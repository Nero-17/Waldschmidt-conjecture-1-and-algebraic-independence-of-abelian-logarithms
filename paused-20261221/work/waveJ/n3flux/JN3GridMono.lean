import Mathlib.Data.Finset.Lattice.Fold

namespace Q484.N3Flux

/-- Raising the lower bound on fixed grid exponents preserves the original
grid witnesses, including any eventual bounds internal to the test. -/
theorem gridThresholdMono {Grid : ℕ → Type*}
    {test : ∀ c, Grid c → Prop} {lower upper : ℕ}
    (h : ∀ c ≥ lower, ∃ grid : Grid c, test c grid)
    (hle : lower ≤ upper) :
    ∀ c ≥ upper, ∃ grid : Grid c, test c grid :=
  fun c hc => h c (le_trans hle hc)

/-- For a fixed grid exponent, enlarge the level threshold to cover the
whole precision box without changing the spaces at any node. -/
theorem gridCommonBoxMono {ι : Type*} {Node : ℕ → Type*}
    {Space : (n : ℕ) → Node n → Type*} (box : Finset ι)
    (W : ∀ n j, Space n j)
    (test : ι → ∀ n j, Space n j → Prop)
    (threshold : ι → ℕ)
    (h : ∀ i ∈ box, ∀ n ≥ threshold i, ∀ j, test i n j (W n j))
    (lower : ℕ) :
    ∀ n ≥ max lower (box.sup threshold), lower ≤ n ∧
      ∀ j, ∀ i ∈ box, test i n j (W n j) := by
  intro n hn
  obtain ⟨hl, hb⟩ := max_le_iff.mp hn
  exact ⟨hl, fun j i hi =>
    h i hi n (le_trans (Finset.le_sup (f := threshold) hi) hb) j⟩

end Q484.N3Flux
