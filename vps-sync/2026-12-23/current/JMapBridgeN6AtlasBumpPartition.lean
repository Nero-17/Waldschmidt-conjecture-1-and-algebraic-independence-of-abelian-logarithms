import Mathlib

namespace Q484.PackSeven

/- N6Kodaira: for n6AtlasAdjoint.part use X = ↥(Ω k) in each chart,
substitute the actual restricted bumps for ρ and identify χ k l on Ω k
with the normalized functions below. Supply nonnegativity and the positive
cover from the geometric atlas. Transfer support containment by the second
lemma on the same space. Smoothness and chart compatibility remain to prove. -/
theorem n6AtlasBumpPartition {X α : Type*} [Fintype α] (ρ : α → X → ℝ)
    (hn : ∀ l x, 0 ≤ ρ l x) (hp : ∀ x, ∃ l, 0 < ρ l x) :
    let χ := fun l x => ρ l x / ∑ i, ρ i x
    (∀ x, ∑ l, χ l x = 1) ∧
    (∀ l x, 0 ≤ χ l x ∧ χ l x ≤ 1) ∧
    (∀ l x, χ l x = 0 ↔ ρ l x = 0) ∧
    (∀ l, {x | χ l x = 0} = {x | ρ l x = 0}) ∧
    (∀ l, Function.support (χ l) = Function.support (ρ l)) := by
  intro χ
  have single (l : α) (x : X) : ρ l x ≤ ∑ i, ρ i x :=
    Finset.single_le_sum (f := fun i => ρ i x) (fun i _ => hn i x) (Finset.mem_univ l)
  have pos (x : X) : 0 < ∑ i, ρ i x := by
    obtain ⟨l,hl⟩ := hp x
    exact hl.trans_le (single l x)
  have zeros (l : α) (x : X) : χ l x = 0 ↔ ρ l x = 0 := by
    simp only [χ, div_eq_zero_iff, (pos x).ne', or_false]
  refine ⟨?_, ?_, zeros, ?_, ?_⟩
  · intro x
    unfold χ
    rw [← Finset.sum_div, div_self (pos x).ne']
  · intro l x
    exact ⟨div_nonneg (hn l x) (pos x).le, (div_le_one (pos x)).mpr (single l x)⟩
  · intro l
    exact Set.ext (zeros l)
  · intro l
    exact Set.ext fun x => not_congr (zeros l x)

theorem n6AtlasBumpPartitionSupport {X α : Type*} [TopologicalSpace X] [Fintype α]
    (ρ : α → X → ℝ) (hn : ∀ l x, 0 ≤ ρ l x) (hp : ∀ x, ∃ l, 0 < ρ l x)
    (l : α) :
    tsupport (fun x => ρ l x / ∑ i, ρ i x) = tsupport (ρ l) := by
  unfold tsupport
  exact congrArg closure ((n6AtlasBumpPartition ρ hn hp).2.2.2.2 l)

#print axioms n6AtlasBumpPartition
#print axioms n6AtlasBumpPartitionSupport
end Q484.PackSeven
