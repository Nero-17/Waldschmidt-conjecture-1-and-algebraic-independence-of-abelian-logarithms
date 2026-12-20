import Q484.Crystal.ExceptionFourPolarProduct

namespace Q484.Crystal

/-- The same two readouts and tensors work on every input, also over finite fields. -/
theorem exceptionNeroFourCoeff {K : Type} [Field K]
    (p q : Fin 4 → K × K) (h : (exceptionFourMatrix p q).det ≠ 0)
    (a b : ℕ) (hab : a + b = 3) :
    ∃ (r s : Fin 5 → K) (R S : (Fin 4 → Fin 2) → K),
      (∀ z : Fin 4 → Fin 2 → K, (∑ x, R x * ∏ j, z j (x j)) = fourPolarRead p q r z) ∧
      (∀ z : Fin 4 → Fin 2 → K, (∑ x, S x * ∏ j, z j (x j)) = fourPolarRead p q s z) ∧
      (∀ u : Fin 2 → K, fourPolarRead p q r (fun _ => u) = u 0 ^ a * u 1 ^ b * u 0) ∧
      (∀ u : Fin 2 → K, fourPolarRead p q s (fun _ => u) = u 0 ^ a * u 1 ^ b * u 1) := by
  let X : Fin 2 → MvPolynomial (Fin 2) K := MvPolynomial.X
  obtain ⟨r, s, hrs⟩ := fourPolarPair p q h X (X 0 ^ a * X 1 ^ b)
    (Submodule.subset_span ⟨a, b, hab, rfl⟩)
  obtain ⟨R, hR⟩ := fourPolarReadTensor (R := K) p q r
  obtain ⟨S, hS⟩ := fourPolarReadTensor (R := K) p q s
  have ev (u : Fin 2 → K) (t : Fin 5 → K) :
      MvPolynomial.aeval u (fourPolarRead p q t (fun _ => X)) =
        fourPolarRead p q t (fun _ => u) := by
    simp only [X, fourPolarRead, fourPolarWord, exceptionFourLinear, map_sum, map_smul,
      map_add, map_mul, MvPolynomial.aeval_X]
  refine ⟨r, s, R, S, hR, hS, ?_, ?_⟩
  · intro u
    have hr : fourPolarRead p q r (fun _ => X) = X 0 ^ a * X 1 ^ b * X 0 := by
      simpa [fourPolarBlock] using hrs 1 0
    rw [← ev, hr]
    simp [X]
  · intro u
    have hs : fourPolarRead p q s (fun _ => X) = X 0 ^ a * X 1 ^ b * X 1 := by
      simpa [fourPolarBlock] using hrs 0 1
    rw [← ev, hs]
    simp [X]

#print axioms exceptionNeroFourCoeff
end Q484.Crystal
