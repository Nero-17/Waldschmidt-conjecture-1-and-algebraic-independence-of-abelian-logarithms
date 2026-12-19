import Q484.MixedSlots.ThreeShiftFrequencyCount23
import Q484.MovingCompare.RowSplit
namespace Q484.MixedSlots
open Q484.Arch
open scoped Classical

theorem threeShiftEdgeMove23 {α : Type} [Fintype α] [DecidableEq α]
    {d N ℓ R : ℕ} (ν : α → Fin d → ℕ) (hν : Function.Injective ν)
    (hl : 0 < ℓ) (hr : 0 < R) (hn : ℓ * R^40 ≤ N)
    (coeff : (α × (Fin d → Fin N)) → ((Fin d → ℤ) →₀ ℂ))
    (bound : ∀ x, ∀ u ∈ (coeff x).support, ∀ i, |u i| ≤ ℓ) :
    let A : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ :=
      Matrix.of fun x y => coeff x (frequency ν y - frequency ν x)
    ∃ B Z : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ, A = B + Z ∧
      (∀ x y, frequencyBox ℓ R x ≠ frequencyBox ℓ R y → B x y = 0) ∧
      Z.rank * R^31 ≤ 2 * d * Fintype.card (α × (Fin d → Fin N)) := by
  intro A
  let edge := Finset.univ.filter fun x : α × (Fin d → Fin N) =>
    ∃ y : α × (Fin d → Fin N),
      (∃ u : Fin d → ℤ, (∀ i, |u i| ≤ ℓ) ∧ frequency ν y = frequency ν x + u) ∧
      frequencyBox ℓ R x ≠ frequencyBox ℓ R y
  let B : Matrix (α × (Fin d → Fin N)) (α × (Fin d → Fin N)) ℂ :=
    Matrix.of fun x y => if x ∈ edge then 0 else A x y
  refine ⟨B, A - B, by abel, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ∈ edge
    · simp [B,hx]
    have hz : A x y = 0 := by
      by_contra h
      have hm : frequency ν y - frequency ν x ∈ (coeff x).support :=
        Finsupp.mem_support_iff.mpr h
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,
        ⟨_,bound x _ hm,by abel⟩,hxy⟩)
    simp [B,hx,hz]
  · have hrank : (A - B).rank ≤ edge.card := by
      apply Q484.MovingCompare.rank_rows edge
      intro x hx y
      simp [B,hx]
    exact (Nat.mul_le_mul_right _ hrank).trans (threeShiftFrequencyCount23 ν hν hl hr hn)

#print axioms threeShiftEdgeMove23
end Q484.MixedSlots
