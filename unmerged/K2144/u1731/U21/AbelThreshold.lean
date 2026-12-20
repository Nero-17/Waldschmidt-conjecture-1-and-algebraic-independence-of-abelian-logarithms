import Q484.Curve.CommonZeros

namespace Q484.Curve

variable {A X Y V K : Type*} [AddCommGroup A] [AddCommGroup Y]
  [AddCommGroup V] [Field K] [Module K V] [CharZero K]

theorem abel_trivial_quotient (Γ : AddSubgroup A) (f : X → A)
    (q : A →+ Y) [Subsingleton Y] (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K) :
    commonZeros Γ f L K = Set.univ := by
  rw [commonZeros_eq]
  exact Set.eq_univ_of_forall fun x => kernel (f x) (Subsingleton.elim _ _)

theorem abel_curve_quotient [Nontrivial Y] (Γ : AddSubgroup A) (f : X → A)
    (q : A →+ Y) (onto : Function.Surjective q) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (o : X) {g : ℕ}
    (abel : Function.Surjective (fun D : Fin g → X => ∑ i, (f (D i) - f o)))
    (curve : (∀ x, q (f x) = q (f o)) ∨ Function.Surjective (q ∘ f))
    (torsion : {y : Y | ∃ n : ℕ, 0 < n ∧ n • y = 0}.Infinite) :
    Function.Surjective (q ∘ f) ∧ (commonZeros Γ f L K).Infinite := by
  have fills : Function.Surjective (q ∘ f) := by
    rcases curve with constant | h
    · obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      obtain ⟨a, ha⟩ := onto y
      obtain ⟨D, hD⟩ := abel a
      apply False.elim
      apply hy
      rw [← ha, ← hD, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_sub, constant (D i), sub_self]
    · exact h
  exact ⟨fills, commonZeros_infinite Γ f q L kernel fills torsion⟩

end Q484.Curve
