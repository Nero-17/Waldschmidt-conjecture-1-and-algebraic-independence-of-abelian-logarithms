import JTreeDescent
import U19Actual

namespace Q484.JTreeDescent

variable {K I : Type*} [Field K] [CharZero K] [IsGalois ℚ K] [Fintype I]

/-- Rational equations of the original space can be tested on the rational
points of the sum of its conjugates, including when the space is zero. -/
theorem rational_equations_on_conjugate_points (S : Set (I → K)) (c : I → ℚ) :
    (∀ x ∈ S, ∑ j, (c j : K) * x j = 0) ↔
    (∀ q : I → ℚ, (fun i => (q i : K)) ∈ conjugateSpan S →
      ∑ j, c j * q j = 0) := by
  classical
  let f : (I → K) →ₗ[K] K :=
    { toFun := fun x => ∑ j, (c j : K) * x j
      map_add' := by
        intro x y
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  constructor
  · intro h q hq
    have hk : conjugateSpan S ≤ LinearMap.ker f := by
      unfold conjugateSpan
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, x, hx, rfl⟩
      exact (U19Actual.rational_annihilator_conjugates c S).mp h σ x hx
    have he : ∑ j, (c j : K) * (q j : K) = 0 := hk hq
    exact_mod_cast he
  · intro h x hx
    have hk : conjugateSpan S ≤ LinearMap.ker f := by
      rw [conjugateSpan_rational S]
      apply Submodule.span_le.mpr
      rintro y ⟨hy, hrat⟩
      have hex : ∀ i, ∃ a : ℚ, (a : K) = y i := by
        intro i
        obtain ⟨a, ha⟩ := hrat i
        exact ⟨a, by simpa using ha⟩
      choose q hq using hex
      have eq : (fun i => (q i : K)) = y := funext hq
      rw [← eq] at hy ⊢
      change ∑ j, (c j : K) * (q j : K) = 0
      exact_mod_cast h q hy
    have hmem : x ∈ conjugateSpan S := by
      unfold conjugateSpan
      exact Submodule.subset_span ⟨AlgEquiv.refl, x, hx, rfl⟩
    exact hk hmem

end Q484.JTreeDescent
