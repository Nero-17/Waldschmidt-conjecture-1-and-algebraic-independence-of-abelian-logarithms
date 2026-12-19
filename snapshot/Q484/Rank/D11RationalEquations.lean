import Q484.Rank.InfiniteDescent
namespace Q484.Rank

theorem d11_rational_equations {K : Type} [Field K] [CharZero K]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] {I : Type*} [Fintype I]
    (S : Set (I → K)) (stable : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ S, σ ∘ x ∈ S)
    (y : I → K) :
    (∀ a : I → K, (∀ x ∈ S, ∑ i, a i * x i = 0) → ∑ i, a i * y i = 0) ↔
    (∀ a : I → ℚ, (∀ x ∈ S, ∑ i, algebraMap ℚ K (a i) * x i = 0) →
        ∑ i, algebraMap ℚ K (a i) * y i = 0) := by
  let ev (x : I → K) : (I → K) →ₗ[K] K :=
    { toFun := fun a => ∑ i, a i * x i
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.mul_sum, mul_assoc] }
  let V := ⨅ x ∈ S, LinearMap.ker (ev x)
  have mem (a : I → K) : a ∈ V ↔ ∀ x ∈ S, ∑ i, a i * x i = 0 := by
    simp only [V, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hs : ∀ (σ : K ≃ₐ[ℚ] K) (a : I → K), a ∈ V → σ ∘ a ∈ V := by
    intro σ a ha
    apply (mem _).mpr
    intro x hx
    have h := congrArg σ ((mem a).mp ha _ (stable σ.symm x hx))
    simpa only [Function.comp_apply, map_sum, map_mul, AlgEquiv.apply_symm_apply,
      map_zero] using h
  constructor
  · exact fun h a => h (algebraMap ℚ K ∘ a)
  · intro h a ha
    have hle : V ≤ LinearMap.ker (ev y) := by
      conv_lhs => rw [stable_space_descent_infinite V hs]
      apply Submodule.span_le.mpr
      rintro _ ⟨hx,q,rfl⟩
      exact h q ((mem _).mp hx)
    exact hle ((mem _).mpr ha)
#print axioms d11_rational_equations
end Q484.Rank
