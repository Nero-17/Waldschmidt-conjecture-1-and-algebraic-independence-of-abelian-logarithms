import JKTreeRational

namespace Q484.JTreeDescent

variable {K I : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [Fintype I]

noncomputable def rationalForm (c : I → ℚ) : Module.Dual ℚ (I → ℚ) where
  toFun q := ∑ i, c i * q i
  map_add' := by
    intro q r
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a q
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The equation space has codimension equal to the dimension of the
descended space. The maximum matrix rank is a separate invariant. -/
theorem descended_equation_dimension (S : Set (I → K)) :
    let W := Submodule.span ℚ {q : I → ℚ |
      (fun i => (q i : K)) ∈ conjugateSpan S}
    (∀ c : I → ℚ, rationalForm c ∈ W.dualAnnihilator ↔
      ∀ x ∈ S, ∑ i, (c i : K) * x i = 0) ∧
    Module.finrank ℚ W + Module.finrank ℚ W.dualAnnihilator = Fintype.card I := by
  intro W
  constructor
  · intro c
    rw [Submodule.mem_dualAnnihilator, rational_equations_on_conjugate_points S c]
    constructor
    · intro h q hq
      exact h q (Submodule.subset_span hq)
    · intro h
      have hk : W ≤ LinearMap.ker (rationalForm c) := by
        apply Submodule.span_le.mpr
        intro q hq
        exact h q hq
      exact fun _ hq => hk hq
  · simpa only [Module.finrank_pi] using Subspace.finrank_add_finrank_dualAnnihilator_eq W

end Q484.JTreeDescent
