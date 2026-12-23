import N5OrderedOptionExpansion

namespace Q484.Tensor
open scoped BigOperators Classical

private theorem endpointSumEstimate {ι G : Type*} [Fintype ι] [NormedAddCommGroup G]
    (f g : ι → G) (len : ι → ℕ) (B L : ℕ)
    (card : Fintype.card ι ≤ B) (total : ∑ i, len i ≤ B * L)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (err : ∀ i, ‖f i - g i‖ ≤ a + b * len i) :
    ‖(∑ i, f i) - ∑ i, g i‖ ≤ (B : ℝ) * (a + b * L) := by
  have hc : (Fintype.card ι : ℝ) ≤ B := by exact_mod_cast card
  have hl : (∑ i, (len i : ℝ)) ≤ (B : ℝ) * L := by exact_mod_cast total
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖f i - g i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (a + b * len i) := Finset.sum_le_sum fun i _ => err i
    _ = (Fintype.card ι : ℝ) * a + b * ∑ i, (len i : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Finset.mul_sum]
    _ ≤ (B : ℝ) * a + b * ((B : ℝ) * L) :=
      add_le_add (mul_le_mul_of_nonneg_right hc ha) (mul_le_mul_of_nonneg_left hl hb)
    _ = _ := by ring

theorem n5OrderedEndpointSum {K E Register Shift G : Type*}
    [Field K] [AddCommGroup E] [Module K E] [NormedAddCommGroup G] (box : Submodule K E)
    (coupling : Bool → Module.End K box)
    (localShift : Register → Shift → Module.End K box)
    (R s : ℕ) (count : Fin s → ℕ) (hc : ∀ i, count i ≤ 3 * R)
    (word : ∀ i, Fin (count i) → List (Bool ⊕ (Register × Shift)))
    (weight : ∀ i, Fin (count i) → K) (correction : Fin s → Module.End K box) :
    ∃ term : ∀ i, Option (Fin (count i)) → Module.End K box,
      (∀ i, term i none = correction i) ∧
      (∀ i j, term i (some j) = weight i j • boxWord1712 box coupling localShift (word i j)) ∧
      ∀ (readout : Module.End K box →+ G)
        (target : (∀ i, Option (Fin (count i))) → G) (ε₀ ε₁ : ℝ),
      0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ p : (∀ i, Option (Fin (count i))),
        ‖readout (List.ofFn (fun i => term i (p i))).prod - target p‖ ≤
          ε₀ + ε₁ * ((∑ i, (p i).elim 0 (fun j => (word i j).length) : ℕ) : ℝ)) →
      ‖readout (List.ofFn (fun i => correction i +
        ∑ j, weight i j • boxWord1712 box coupling localShift (word i j))).prod -
          ∑ p, target p‖ ≤
        (((3 * R + 1)^s : ℕ) : ℝ) *
          (ε₀ + ε₁ * ((∑ i, Finset.univ.sup (fun j => (word i j).length) : ℕ) : ℝ)) := by
  obtain ⟨term, hn, hs, _, _, expansion, _, card, total⟩ :=
    n5OrderedOptionExpansion box coupling localShift R s count hc word weight correction
  refine ⟨term, hn, hs, ?_⟩
  intro readout target ε₀ ε₁ h₀ h₁ err
  rw [expansion, map_sum]
  exact endpointSumEstimate
    (fun p : ∀ i, Option (Fin (count i)) => readout (List.ofFn (fun i => term i (p i))).prod)
    target (fun p => ∑ i, (p i).elim 0 (fun j => (word i j).length))
    ((3 * R + 1)^s) (∑ i, Finset.univ.sup (fun j => (word i j).length))
    card total ε₀ ε₁ h₀ h₁ err

#print axioms n5OrderedEndpointSum
end Q484.Tensor
