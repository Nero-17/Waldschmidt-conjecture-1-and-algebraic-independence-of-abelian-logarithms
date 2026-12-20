import Q484.Perimeter.UniformSteiner

namespace Q484.Perimeter

def joiningLengths25 {S : Type} (p : S → ℝ × ℝ) : Set ℝ :=
  {L | ∃ (U : Type) (_ : Fintype U) (e : S ↪ U) (x : U → ℝ × ℝ),
    (∀ i, x (e i) = p i) ∧ TreeSpan x Set.univ L}

theorem joiningLengths25_inf {S : Type} (p : S → ℝ × ℝ)
    {U : Type} [Fintype U] (e : S ↪ U) (x : U → ℝ × ℝ)
    (he : ∀ i, x (e i) = p i) {L : ℝ} (tree : TreeSpan x Set.univ L)
    {w B c : ℝ} (bound : ∀ l ∈ joiningLengths25 p, w ≤ B + l * c) :
    w ≤ B + sInf (joiningLengths25 p) * c := by
  have hL : L ∈ joiningLengths25 p := ⟨U, inferInstance, e, x, he, tree⟩
  rcases lt_or_ge 0 c with hc | hc
  · rw [← sub_le_iff_le_add', ← div_le_iff₀ hc]
    apply le_csInf ⟨L, hL⟩
    intro l hl
    rw [div_le_iff₀ hc, sub_le_iff_le_add']
    exact bound l hl
  · have hb : BddBelow (joiningLengths25 p) := by
      refine ⟨0, ?_⟩
      rintro l ⟨V, _, _, _, _, ht⟩
      exact ht.nonneg
    exact (bound L hL).trans
      (add_le_add_right (mul_le_mul_of_nonpos_right (csInf_le hb hL) hc) _)

#print axioms joiningLengths25_inf
end Q484.Perimeter
