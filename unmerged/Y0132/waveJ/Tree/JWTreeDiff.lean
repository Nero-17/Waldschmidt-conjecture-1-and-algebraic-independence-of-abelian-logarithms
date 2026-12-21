import Q484.Curve.CommonZeros

namespace Q484.Curve

variable {A X Y V K : Type*} [AddCommGroup A] [AddCommGroup Y]
  [AddCommGroup V] [Field K] [Module K V] [CharZero K]

/-- The generation test ranges only over point groups of abelian subvarieties. -/
theorem projected_surjective_of_difference_generation [Nontrivial Y]
    (f : X → A) (q : A →+ Y) (onto : Function.Surjective q)
    (subvariety : AddSubgroup A → Prop) (kernel : subvariety q.ker)
    (generates : ∀ H : AddSubgroup A, subvariety H →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (curve : (∀ x y, q (f x) = q (f y)) ∨ Function.Surjective (q ∘ f)) :
    Function.Surjective (q ∘ f) := by
  rcases curve with constant | fills
  · have top : q.ker = ⊤ := by
      apply generates q.ker kernel
      intro x y
      rw [AddMonoidHom.mem_ker, map_sub, constant x y, sub_self]
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    obtain ⟨a, ha⟩ := onto y
    apply False.elim
    apply hy
    rw [← ha, ← AddMonoidHom.mem_ker, top]
    exact AddSubgroup.mem_top a
  · exact fills

theorem commonZeros_of_difference_generation [Nontrivial Y]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ Y)
    (onto : Function.Surjective q) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (subvariety : AddSubgroup A → Prop) (geometric : subvariety q.ker)
    (generates : ∀ H : AddSubgroup A, subvariety H →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (curve : (∀ x y, q (f x) = q (f y)) ∨ Function.Surjective (q ∘ f))
    (torsion : {y : Y | ∃ n : ℕ, 0 < n ∧ n • y = 0}.Infinite) :
    Function.Surjective (q ∘ f) ∧
      (∀ x : X, (∃ n : ℕ, 0 < n ∧ n • q (f x) = 0) → x ∈ commonZeros Γ f L K) ∧
      (commonZeros Γ f L K).Infinite := by
  have fills := projected_surjective_of_difference_generation f q onto
    subvariety geometric generates curve
  refine ⟨fills, ?_, commonZeros_infinite Γ f q L kernel fills torsion⟩
  rintro x ⟨n, hn, h⟩
  exact commonZeros_torsion Γ f q L kernel x n hn h

end Q484.Curve
