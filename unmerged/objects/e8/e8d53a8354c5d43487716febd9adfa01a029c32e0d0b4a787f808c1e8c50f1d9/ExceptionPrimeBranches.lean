import Q484.Crystal.ExceptionCanonicalSupply

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
variable (N : α → κ → Frame K)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- For every prime, including those above three, only two-point data are
needed for both exceptional sets. The two Betti realizations may differ. -/
theorem exceptionAllPrimes {prime : ℕ} [Fact prime.Prime]
    (supply : ∀ s : Finset α, s.Nonempty → ∃ x, ExceptionCanonicalSupply k N s prime x) :
    (∀ s : Finset α, s.Nonempty →
      Algebra.trdeg k (periodField k (endoEntries N) s) ≤ ((3 * s.card : ℕ) : Cardinal) ∧
      ((3 * s.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) s) + 1) ∧
    Set.Subsingleton {i | Algebra.trdeg k (cmOperatorField k (N i)) < 3} ∧
    Set.Subsingleton {i | ∃ (B : M₂) (U : κ → M₂), B.det ≠ 0 ∧
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) ∧
      (∀ d, B * N i d = U d * B) ∧ cmHodgeLine k B} := by
  classical
  have h : periodBounds k (endoEntries N) := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨x,data⟩ := supply s hs
      have b := exceptionSupplyBounds k N s data
      exact ⟨b.1,b.2.1⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      have hz : Algebra.trdeg k (⊥ : IntermediateField k K) = 0 :=
        trdeg_eq_zero (R := k) (A := ↥(⊥ : IntermediateField k K))
      have hempty : (⋃ i ∈ (∅ : Finset α), endoEntries N i) = ∅ := by
        ext z
        simp
      rw [periodField, hempty, IntermediateField.adjoin_empty, hz]
      simp
  exact ⟨fun s _ => h s, exceptionOriginalUnique k N h⟩

/-- At three the extra condition concerns the single entry selected by the
same canonical comparison data. A different reference is allowed for each family. -/
theorem exceptionAtThree
    (supply : ∀ s : Finset α, s.Nonempty →
      ∃ x ∈ (⊥ : IntermediateField k K), ExceptionCanonicalSupply k N s 3 x) :
    (∀ s : Finset α, s.Nonempty →
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal)) ∧
    (∀ i (B : M₂) (U : κ → M₂), B.det ≠ 0 →
      (∀ d a b, U d a b ∈ Set.range (algebraMap k K)) →
      (∀ d, B * N i d = U d * B) → ¬ cmHodgeLine k B) := by
  have full (s : Finset α) (hs : s.Nonempty) :
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal) := by
    obtain ⟨x,hx,data⟩ := supply s hs
    exact (exceptionSupplyBounds k N s data).2.2 hx
  refine ⟨full, ?_⟩
  intro i B U hd ha he
  apply cmHodgeFull k B hd U (N i) ha he
  have h := full {i} (Finset.singleton_nonempty i)
  have hi : (⋃ j ∈ ({i} : Finset α), endoEntries N j) = endoEntries N i := by
    ext z
    simp
  rw [periodField, hi] at h
  have hc : ((3 * ({i} : Finset α).card : ℕ) : Cardinal) = 3 := by simp
  rw [hc] at h
  exact h.ge

#print axioms exceptionAllPrimes
#print axioms exceptionAtThree
end Q484.Crystal




