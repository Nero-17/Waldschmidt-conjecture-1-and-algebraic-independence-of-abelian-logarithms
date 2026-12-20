import Q484.Crystal.ExceptionCanonicalSupply

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ β : Type} [Field K] [CharZero K] [DecidableEq α]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem exceptionPairSupplyN6 (N : α → κ → Frame K) (cls : α → β)
    {p : ℕ} [Fact p.Prime]
    (supply : ∀ i j, cls i ≠ cls j → ∃ x, ExceptionCanonicalSupply k N {i,j} p x) :
    ∀ i j, cls i ≠ cls j →
      (5 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) {i,j}) := by
  intro i j hij
  obtain ⟨x,data⟩ := supply i j hij
  obtain ⟨upper,lower,_⟩ := exceptionSupplyBounds k N {i,j} data
  have eq := Cardinal.cast_toNat_of_lt_aleph0 (upper.trans_lt Cardinal.natCast_lt_aleph0)
  rw [← eq] at lower ⊢
  have card : ({i,j} : Finset α).card = 2 := Finset.card_pair (fun h => hij (congrArg cls h))
  rw [card] at lower
  have bound : 3 * 2 ≤ (Algebra.trdeg k (periodField k (endoEntries N) {i,j})).toNat + 1 := by
    exact_mod_cast lower
  have result : 5 ≤ (Algebra.trdeg k (periodField k (endoEntries N) {i,j})).toNat := by
    omega
  exact_mod_cast result

#print axioms exceptionPairSupplyN6
end Q484.Crystal
