import Q484.Rank.D11RationalEquations

namespace Q484.Rank

theorem d11_common_separator {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] {I J : Type*} [Fintype I]
    (S : J → Set (I → K))
    (stable : ∀ σ : K ≃ₐ[ℚ] K, ∀ j, ∀ x ∈ S j, ∃ k, σ ∘ x ∈ S k)
    (y a : I → K) (ann : ∀ j, ∀ x ∈ S j, ∑ i, a i * x i = 0)
    (sep : ∑ i, a i * y i ≠ 0) :
    ∃ q : I → ℚ, (∀ j, ∀ x ∈ S j, ∑ i, algebraMap ℚ K (q i) * x i = 0) ∧
      ∑ i, algebraMap ℚ K (q i) * y i ≠ 0 := by
  classical
  by_contra h
  apply sep
  have hs : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ {z | ∃ j, z ∈ S j},
      σ ∘ x ∈ {z | ∃ j, z ∈ S j} := by
    rintro σ x ⟨j,hx⟩
    exact stable σ j x hx
  refine (d11_rational_equations _ hs y).mpr ?_ a ?_
  · intro q hq
    by_contra hn
    exact h ⟨q, fun j x hx => hq x ⟨j,hx⟩, hn⟩
  · rintro x ⟨j,hx⟩
    exact ann j x hx

#print axioms d11_common_separator
end Q484.Rank
