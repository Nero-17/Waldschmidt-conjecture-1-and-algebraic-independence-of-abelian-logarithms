import Q484.Crystal.ExceptionFourMultiplicity

namespace Q484.Crystal
open Module Polynomial

/-- An auxiliary cyclotomic extension of a number field has enough independent
weights as soon as the rational degree of a primitive root is large enough. -/
theorem exceptionFourWeightDegree (E : Type) [Field E] [NumberField E]
    (n : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ n ≤ finrank E (CyclotomicField p E) := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (finrank ℚ E * n + 1)
  letI : NeZero p := ⟨hprime.ne_zero⟩
  letI : FiniteDimensional E (CyclotomicField p E) :=
    IsCyclotomicExtension.finiteDimensional {p} E _
  have hz := IsCyclotomicExtension.zeta_spec p E (CyclotomicField p E)
  have hdeg := minpoly.natDegree_le (A := ℚ)
    (IsCyclotomicExtension.zeta p E (CyclotomicField p E))
  rw [← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hprime.pos),
    natDegree_cyclotomic, Nat.totient_prime hprime,
    ← Module.finrank_mul_finrank ℚ E (CyclotomicField p E)] at hdeg
  refine ⟨p,hprime,?_⟩
  have hl : finrank ℚ E * n ≤ p-1 := by omega
  exact Nat.le_of_mul_le_mul_left (hl.trans hdeg) (Module.finrank_pos (R := ℚ) (M := E))

theorem exceptionFourAlgebraicWeights (E I : Type) [Field E] [NumberField E]
    [Algebra E ℂ] [Fintype I] :
    ∃ c : I → ℂ, LinearIndependent E c ∧ ∀ i, IsAlgebraic ℚ (c i) := by
  obtain ⟨p,_,hsize⟩ := exceptionFourWeightDegree E (Fintype.card I)
  letI : FiniteDimensional E (CyclotomicField p E) :=
    IsCyclotomicExtension.finiteDimensional {p} E _
  obtain ⟨v,hv⟩ := exceptionFourMultiplicityWeights E (CyclotomicField p E) I hsize
  let j : CyclotomicField p E →ₐ[E] ℂ := IsAlgClosed.lift
  refine ⟨j ∘ v, hv.map' j.toLinearMap (LinearMap.ker_eq_bot.mpr j.injective), ?_⟩
  intro i
  exact IsAlgebraic.algHom (j.restrictScalars ℚ) (Algebra.IsAlgebraic.isAlgebraic (v i))

#print axioms exceptionFourWeightDegree
#print axioms exceptionFourAlgebraicWeights
end Q484.Crystal
