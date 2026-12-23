import N49FiberDimension
import N49ProjectionBudget

namespace Q484.Curve
open Module

variable {K J : Type*} [Field K] [Fintype J]
    {V : J → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]

/-- The plane at a block is shared by all copies of its factor. -/
def N49VaryingFiber (S : ∀ j, Submodule K (V j)) (s r a : J → ℕ) : Prop :=
  let P := ∀ j, {W : Submodule K (V j) // S j ≤ W ∧ finrank K W = r j}
  let Q := ∀ j, {U : Submodule K (V j ⧸ S j) // finrank K U = r j - s j}
  let strict := 1 + (∑ j, (r j - s j) * (a j - r j)) < ∑ j, r j * (a j - r j)
  ((∃ j, r j < s j) → IsEmpty P) ∧
  ((∀ j, s j ≤ r j) →
    (∃ e : P ≃ Q,
      (∀ W j, (e W j).val = (W j).val.map (S j).mkQ) ∧
      (∀ U j, (e.symm U j).val = (U j).val.comap (S j).mkQ)) ∧
    (∀ j, finrank K (V j ⧸ S j) = a j - s j ∧
      (a j - s j) - (r j - s j) = a j - r j ∧
      r j * (a j - r j) - (r j - s j) * (a j - r j) = s j * (a j - r j)) ∧
    (2 ≤ ∑ j, s j * (a j - r j) → strict) ∧
    ∀ i j, i ≠ j → 1 ≤ s i * (a i - r i) → 1 ≤ s j * (a j - r j) → strict)

/- N49Incidence, 4642–4662: instantiate J by the factor/embedding blocks,
   S by the stacked row spaces and hs,ha by the ranks on the constant-rank
   open. Use the quotient coordinates in the incidence fibre. Construction
   of the relative scheme and the projection dimension estimate are still
   required at the parent call site. -/
theorem n49VaryingFiberBudget (S : ∀ j, Submodule K (V j)) (s r a : J → ℕ)
    (hs : ∀ j, finrank K (S j) = s j) (ha : ∀ j, finrank K (V j) = a j)
    (hr : ∀ j, r j ≤ a j) : N49VaryingFiber S s r a := by
  classical
  have fiber := fun j => n49_fiber_dimension (S j) (s j) (r j) (a j) (hs j) (ha j) (hr j)
  unfold N49VaryingFiber
  intro P Q strict
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨fun W => ((fiber j).1 hj).false (W j)⟩
  intro fit
  have quot := fun j => (fiber j).2 (fit j)
  choose e he using fun j => (quot j).1
  have bound : 2 ≤ ∑ j, s j * (a j - r j) → strict :=
    Q484.n49ProjectionBudget Finset.univ s r a (fun j _ => fit j) (fun j _ => hr j)
  refine ⟨⟨Equiv.piCongrRight e,fun W j => (he j).1 (W j),
    fun U j => (he j).2 (U j)⟩,fun j => (quot j).2,bound,?_⟩
  intro i j hij hi hj
  apply bound
  have pair : 2 ≤ ∑ t ∈ ({i,j} : Finset J), s t * (a t - r t) := by
    rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    exact Nat.add_le_add hi hj
  exact pair.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

theorem n49VaryingFactorFiber (S : ∀ j, Submodule K (V j)) (s a m n : J → ℕ)
    (hs : ∀ j, finrank K (S j) = s j) (ha : ∀ j, finrank K (V j) = a j) :
    N49VaryingFiber S s (fun j => min (a j) (m j * n j)) a ∧
    (∀ j, a j - min (a j) (m j * n j) = a j - m j * n j) := by
  refine ⟨n49VaryingFiberBudget S s _ a hs ha (fun j => min_le_left _ _),?_⟩
  intro j
  omega

#print axioms n49VaryingFiberBudget
#print axioms n49VaryingFactorFiber
end Q484.Curve
