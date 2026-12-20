import Q484.MoveSpace

namespace Q484.MovingCompare
open Filter Q484.Tensor Q484.Stopping
open scoped Classical

/-- The space is fixed before the precision is selected. The index type at a level
may restrict the embeddings separately at each finite place and grid node. -/
theorem selected_node_space_tests {d k : ℕ} {m : ℕ → ℕ} {D R : ℕ → ℝ}
    {η E accuracy : ℝ} {I : ℕ → Type}
    (S : ∀ j, I j → AddSubgroup ((Fin k → Fin d) → ZMod (m j ^ k)))
    (W : ∀ j, I j → Submodule ℚ ((Fin k → Fin d) → ℚ))
    (h : ∀ j, I j → EuclideanSpace ℂ (Fin k → Fin d))
    (hm : ∀ᶠ j in atTop, 0 < m j) (hD : ∀ᶠ j in atTop, 1 ≤ D j)
    (hη : 0 ≤ η) (ha : 0 < accuracy)
    (hi : ∀ᶠ j in atTop, ∀ i, (S j i).index = m j)
    (hw : ∀ᶠ j in atTop, ∀ i, satisfies (S j i) (D j) η (W j i))
    (hdist : ∀ c : ℝ, 0 < c → ∀ᶠ j in atTop, ∀ i,
      Metric.infDist (h j i) (complexSpace (W j i) : Set _) ≤
        (2 : ℝ) ^ (-((m j : ℝ) * D j ^ (2 * exponent d k) * R j ^ c))) :
    ∀ᶠ j in atTop, ∀ i,
      satisfies (S j i) (D j) η (W j i) ∧
      Metric.infDist (h j i) (complexSpace (W j i) : Set _) ≤
        (2 : ℝ) ^ (-((m j : ℝ) * D j ^ (2 * exponent d k) *
          R j ^ (max (E + 3) accuracy + 2 + 1))) ∧
      ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice (W j i)),
        D j ^ (η + 2 * exponent d k * k * w) * (∏ r, ‖(v r).val‖) ≤
          ((S j i ⊔ (lattice (W j i)).toAddSubgroup.map
            (reduceIntegral (m j ^ k))).index : ℝ) ∧
        ∀ r, ‖(v r).val‖ ≤ (m j : ℝ) := by
  have hp : 0 < max (E + 3) accuracy := ha.trans_le (le_max_right _ _)
  filter_upwards [hm, hD, hi, hw,
    hdist (max (E + 3) accuracy + 2 + 1) (by positivity)] with j hj hDj hij hwj hdj
  exact fun i => ⟨hwj i, hdj i, basis_bound hj (hij i) hDj hη (hwj i)⟩

end Q484.MovingCompare
