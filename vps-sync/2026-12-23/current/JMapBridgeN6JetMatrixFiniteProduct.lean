import Q484.Arch.JetOperator
import Q484.Smooth.JetLayers

namespace Q484.Arch
open Q484.Smooth
set_option maxHeartbeats 1800000

private theorem n6JetComplementInjective (i l m : ℕ) (hl : l ≤ i) (hm : m ≤ i)
    (he : i - l = i - m) : l = m := by omega

private theorem n6JetComplementLower (i j t : ℕ) (hj : j ≤ i) (ht : t ≤ i - j) :
    j ≤ i - t := by omega

private theorem n6JetComplementTranslate (i j l : ℕ) (hl : l ≤ i) :
    l - j = i - j - (i - l) := by omega

/- N6Jet, at the multiplication of the two truncated operators. Substitute
   the two actual coefficient families for a and b, and the paper cutoff
   and dimension for J and d in n6JetIndicesFiniteProduct. Identify the
   original analytic product coefficients with the displayed convolution
   before rechecking the call. The cutoff lemma discharges downward closure. -/
theorem n6JetMatrixFiniteProduct {d : ℕ} (S : Finset (Fin d → ℕ))
    (down : ∀ i ∈ S, ∀ l ≤ i, l ∈ S) (a b : (Fin d → ℕ) → ℂ) :
    jetMulMatrix S a * jetMulMatrix S b =
      jetMulMatrix S (fun k => ∑ t ∈ Finset.Iic k, a t * b (k-t)) := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [jetMulMatrix, Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · rw [if_pos h]
    let D := Finset.univ.filter (fun l : ↥S => l.val ≤ i.val ∧ j.val ≤ l.val)
    have bounds (l : ↥S) (hl : l ∈ D) : l.val ≤ i.val ∧ j.val ≤ l.val :=
      (Finset.mem_filter.mp hl).2
    trans ∑ l ∈ D, a (i.val - l.val) * b (l.val - j.val)
    · unfold D
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro l _
      by_cases hi : l.val ≤ i.val <;> by_cases hj : j.val ≤ l.val <;> simp [hi,hj]
    · refine Finset.sum_bij (fun l _ => i.val - l.val) ?_ ?_ ?_ ?_
      · intro l hl
        exact Finset.mem_Iic.mpr fun x => Nat.sub_le_sub_left ((bounds l hl).2 x) _
      · intro l hl m hm he
        apply Subtype.ext
        funext x
        have hlx := (bounds l hl).1 x
        have hmx := (bounds m hm).1 x
        have hx := congrFun he x
        simp only [Pi.sub_apply] at hx
        exact n6JetComplementInjective (i.val x) (l.val x) (m.val x) hlx hmx hx
      · intro t ht
        have ht' := Finset.mem_Iic.mp ht
        have hi : i.val - t ≤ i.val := fun x => Nat.sub_le _ _
        have hj : j.val ≤ i.val - t := by
          intro x
          have hx := h x
          have tx := ht' x
          simp only [Pi.sub_apply] at tx ⊢
          exact n6JetComplementLower (i.val x) (j.val x) (t x) hx tx
        refine ⟨⟨i.val - t, down i.val i.property _ hi⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩, ?_⟩
        change i.val - (i.val - t) = t
        funext x
        have tx := ht' x
        simp only [Pi.sub_apply] at tx ⊢
        omega
      · intro l hl
        have he : l.val - j.val = i.val - j.val - (i.val - l.val) := by
          funext x
          have hx := (bounds l hl).1 x
          simp only [Pi.sub_apply]
          exact n6JetComplementTranslate (i.val x) (j.val x) (l.val x) hx
        exact congrArg (fun u => a (i.val - l.val) * b u) he
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hi : l.val ≤ i.val
    · have hj : ¬ j.val ≤ l.val := fun hj => h (hj.trans hi)
      simp [hj]
    · simp [hi]

theorem n6JetIndicesFiniteProduct (d J : ℕ) (a b : (Fin d → ℕ) → ℂ) :
    jetMulMatrix (jetIndices d J) a * jetMulMatrix (jetIndices d J) b =
      jetMulMatrix (jetIndices d J) (fun k => ∑ t ∈ Finset.Iic k, a t * b (k-t)) := by
  refine n6JetMatrixFiniteProduct _ ?_ a b
  intro i hi l hl
  exact (mem_jetIndices d J l).mpr
    (lt_of_le_of_lt (Finset.sum_le_sum (fun x _ => hl x)) ((mem_jetIndices d J i).mp hi))

#print axioms n6JetIndicesFiniteProduct
end Q484.Arch
