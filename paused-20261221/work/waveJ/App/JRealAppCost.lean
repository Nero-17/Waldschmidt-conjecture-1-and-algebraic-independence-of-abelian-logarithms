import JDirectAppPrice
import FiniteSubsetU30

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

theorem actualTwoPoint1444 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) (a b : ℝ × ℝ) :
    let V : Set (ℝ × ℝ) := {a,b}
    cost V (fun x : V => x.val)
      (fun i => i ∈ (Set.univ : Set V) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) = cartesianLength a b := by
  intro V
  exact (ordinary_finite_subset_U30 cost h V ⟨a, by simp [V]⟩).trans
    (forcedPair1431 cost h a b)

theorem actualGlobalDiagonal1444 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) {S : Type} [Fintype S] [Nonempty S]
    (p : S → ℝ × ℝ) (hx : Function.Injective p) (D : Type) [Fintype D] [Nonempty D] :
    cost S p (fun i => i ∈ (Set.univ : Set S) → D)
      (fullDiagonal Set.univ D) =
      δ (Set.range p) * (Real.log (Fintype.card D) / Real.log 2) := by
  let F := canonicalFlat cost h
  have pair := flatPair F h
  have hp := perimeter_from_diagonals
    (unpricedPlane F (selectorPrice_empty cost))
    (unpricedDiagonals F (selectorPrice_empty cost))
    (flatPositive F pair) pair
  have hv := F.globalDiagonal p hx D
  rw [hp _ (Set.finite_range p) (Set.range_nonempty p)] at hv
  exact hv

theorem actualNetworkPrice1444 (cost : ProbeGlobalCost)
    (h : (probeEuclideanTarget cost).ordinary) {S J : Type} [Fintype S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p) (I : J → Set S)
    (hi : ∀ j, (I j).Nonempty) (D : J → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)] :
    (∑ j, cost (I j) (fun i : I j => p i.val)
      (fun i => i ∈ (Set.univ : Set (I j)) → D j) (fullDiagonal Set.univ (D j))) =
      ∑ j, δ (p '' I j) * (Real.log (Fintype.card (D j)) / Real.log 2) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  letI : Nonempty (I j) := (hi j).to_subtype
  have hr : Set.range (fun i : I j => p i.val) = p '' I j := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi',rfl⟩
      exact ⟨⟨i,hi'⟩,rfl⟩
  rw [actualGlobalDiagonal1444 cost h (fun i : I j => p i.val)
    (hp.comp Subtype.val_injective) (D j), hr]

end Q484.Perimeter
