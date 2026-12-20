import JTreeInf

namespace Q484.Crystal.NeroFirstCopy
open Q484.Perimeter

theorem common_joining_witness_JL {S : Type} (p : S → ℝ × ℝ)
    {U : Type} [Fintype U] (f : S ↪ U) (y : U → ℝ × ℝ)
    (hy : ∀ i, y (f i) = p i) {L : ℝ} (tree : TreeSpan y Set.univ L)
    {η B c budget : ℝ} (hη : 0 < η)
    (gap : B + sInf (joiningLengths25 p) * c < budget) :
    (joiningLengths25 p).Nonempty ∧
    ∃ (V : Type) (_ : Fintype V) (e : S ↪ V) (x : V → ℝ × ℝ) (l : ℝ),
      (∀ i, x (e i) = p i) ∧ TreeSpan x Set.univ l ∧
      sInf (joiningLengths25 p) ≤ l ∧ l < sInf (joiningLengths25 p) + η ∧
      l < L + η ∧ B + l * c < budget := by
  have hL : L ∈ joiningLengths25 p := ⟨U, inferInstance, f, y, hy, tree⟩
  have hne : (joiningLengths25 p).Nonempty := ⟨L, hL⟩
  have hb : BddBelow (joiningLengths25 p) := by
    refine ⟨0, ?_⟩
    rintro t ⟨V, _, _, _, _, ht⟩
    exact ht.nonneg
  have hd : 0 < |c| + 1 := by positivity
  obtain ⟨l, ⟨V, inst, e, x, hx, ht⟩, hlo, hhi⟩ :=
    joining_tree_approx_J25 p hne (lt_min hη (div_pos (sub_pos.mpr gap) hd))
  rw [← sub_lt_iff_lt_add', lt_min_iff] at hhi
  refine ⟨hne, V, inst, e, x, l, hx, ht, hlo, sub_lt_iff_lt_add'.mp hhi.1, ?_, ?_⟩
  · linarith [csInf_le hb hL, hhi.1]
  · have h₁ := (lt_div_iff₀ hd).mp hhi.2
    have h₂ := mul_le_mul_of_nonneg_left
      (show c ≤ |c| + 1 by linarith [le_abs_self c]) (sub_nonneg.mpr hlo)
    nlinarith

#print axioms common_joining_witness_JL
end Q484.Crystal.NeroFirstCopy
