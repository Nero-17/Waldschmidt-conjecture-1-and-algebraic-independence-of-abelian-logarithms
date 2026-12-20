import JKSections

open scoped TensorProduct
namespace Q484.PositiveSection

theorem correctedSectionOfSpan {F B I J : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] (z : I → B)
    (f cut v : (B →ₐ[F] ℂ) → ℂ) (M g : ℕ) (C U V : ℝ)
    (indices : Finset J) (a : J → B ⊗[F] ℂ)
    (hspan : (fun x => cut x * f x * frame z x ^ M - v x) ∈
      Submodule.span ℂ (Set.range (fun j : ↥indices =>
        fun x : B →ₐ[F] ℂ => chartEval x (a j.val) * frame z x ^ M)))
    (bound : ∀ x, ‖cut x * f x * frame z x ^ M - v x‖ ≤ C * (M : ℝ) ^ g * (U + V)) :
    ∃ s : B ⊗[F] ℂ, (∀ x, chartEval x s * frame z x ^ M =
      cut x * f x * frame z x ^ M - v x) ∧
      ∀ x, ‖chartEval x s * frame z x ^ M‖ ≤ C * (M : ℝ) ^ g * (U + V) := by
  have realize : ∀ y ∈ Submodule.span ℂ (Set.range (fun j : ↥indices =>
        fun x : B →ₐ[F] ℂ => chartEval x (a j.val) * frame z x ^ M)),
      ∃ s : B ⊗[F] ℂ, ∀ x, chartEval x s * frame z x ^ M = y x := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact ⟨a j.val, fun _ => rfl⟩
    | zero => exact ⟨0, fun x => by simp⟩
    | add y w _ _ ih ik =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,ht⟩ := ik
      exact ⟨s + t, fun x => by rw [map_add, add_mul, hs x, ht x, Pi.add_apply]⟩
    | smul c y _ ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨((1 : B) ⊗ₜ[F] c) * s, ?_⟩
      intro x
      have hc : chartEval x ((1 : B) ⊗ₜ[F] c) = c := by
        change x 1 * c = c
        rw [map_one, one_mul]
      rw [map_mul, hc, mul_assoc, hs x, Pi.smul_apply, smul_eq_mul]
  obtain ⟨s,hs⟩ := realize _ hspan
  refine ⟨s,hs,?_⟩
  intro x
  rw [hs x]
  exact bound x

end Q484.PositiveSection
