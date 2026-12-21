import Mathlib
namespace Q484.ManyRows
variable {ι α β : Type*} [DecidableEq α] [DecidableEq β]
theorem both_union_bound (curves : Finset ι) (complexRows : ι → Finset α)
    (arithmeticRows : ι → Finset β) (budget : ι → ℕ) (total : ℕ)
    (h : ∀ i ∈ curves, (complexRows i).card + (arithmeticRows i).card ≤ budget i)
    (ht : (∑ i ∈ curves, budget i) ≤ total) :
    (curves.biUnion complexRows).card + (curves.biUnion arithmeticRows).card ≤ total := by
  calc
    _ ≤ (∑ i ∈ curves, (complexRows i).card) +
        (∑ i ∈ curves, (arithmeticRows i).card) :=
      Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    _ ≤ total := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_le_sum h).trans ht
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
def correct (A : V →ₗ[K] (ι → K)) (s : (ι → K) →ₗ[K] V) : V →ₗ[K] V :=
  LinearMap.id - s.comp A
theorem simultaneous (A : V →ₗ[K] (ι → K)) (s : (ι → K) →ₗ[K] V)
    (hs : Function.RightInverse s A) (x : V) (i : ι) :
    A (correct A s x) i = 0 := by
  change A (x - s (A x)) i = 0
  rw [map_sub, hs (A x), sub_self] <;> rfl
theorem fixes (A : V →ₗ[K] (ι → K)) (s : (ι → K) →ₗ[K] V)
    (x : V) (hx : ∀ i, A x i = 0) : correct A s x = x := by
  have h : A x = 0 := funext hx
  change x - s (A x) = x
  rw [h, map_zero, sub_zero]
end Q484.ManyRows
