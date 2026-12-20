import Q484.Curve.RationalLieMultiplicity

namespace Q484.Curve
open Module
open scoped TensorProduct Matrix

set_option maxHeartbeats 2500000 in
/-- Count the columns in the two Hodge summands of rational homology. -/
theorem blockHodgePair {D σ : Type} [DivisionRing D] [Algebra ℚ D]
    [FiniteDimensional ℚ D] [Fintype σ] {n g : ℕ}
    {M : Type} [AddCommGroup M] [Module ℚ M] [Module D M] [IsScalarTower ℚ D M]
    [FiniteDimensional ℚ M]
    (W : (ℂ ⊗[ℚ] D) ≃ₐ[ℂ] (σ → Matrix (Fin n) (Fin n) ℂ))
    (ρ : (ℂ ⊗[ℚ] D) →ₐ[ℂ] Module.End ℂ ((Fin g → ℂ) × (Fin g → ℂ)))
    (a : σ → ℕ) (c : σ → σ)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] ((Σ s, Fin n × Fin (a s)) → ℂ))
    (U : (Fin g → ℂ) ≃ₗ[ℂ] ((Σ s, Fin n × Fin (a (c s))) → ℂ))
    (hT : ∀ (s : σ) (r : ℂ ⊗[ℚ] D) (p : Fin (a s)) x,
      (fun v => T (ρ r x).1 ⟨s,v,p⟩) = W r s *ᵥ (fun v => T x.1 ⟨s,v,p⟩))
    (hU : ∀ (s : σ) (r : ℂ ⊗[ℚ] D) (p : Fin (a (c s))) x,
      (fun v => U (ρ r x).2 ⟨s,v,p⟩) = W r s *ᵥ (fun v => U x.2 ⟨s,v,p⟩))
    (e : (ℂ ⊗[ℚ] M) ≃ₗ[ℂ] ((Fin g → ℂ) × (Fin g → ℂ)))
    (he : ∀ (d : D) (v : M), ρ ((1 : ℂ) ⊗ₜ[ℚ] d) (e (1 ⊗ₜ[ℚ] v)) =
      e (1 ⊗ₜ[ℚ] (d • v))) (s : σ) :
    (a s + a (c s)) * finrank ℚ D = 2 * g * n := by
  classical
  let join : ((Fin g → ℂ) × (Fin g → ℂ)) →ₗ[ℂ]
      ((Σ t, Fin n × Fin (a t + a (c t))) → ℂ) :=
    { toFun := fun x i => Sum.elim
        (fun p => T x.1 ⟨i.1,i.2.1,p⟩) (fun p => U x.2 ⟨i.1,i.2.1,p⟩)
        (finSumFinEquiv.symm i.2.2)
      map_add' := by
        intro x y
        funext i
        cases h : finSumFinEquiv.symm i.2.2 <;> simp [h]
      map_smul' := by
        intro z x
        funext i
        cases h : finSumFinEquiv.symm i.2.2 <;> simp [h] }
  have inj : Function.Injective join := by
    intro x y h
    apply Prod.ext
    · apply T.injective
      funext i
      obtain ⟨t,v,p⟩ := i
      simpa [join] using congrFun h ⟨t,v,finSumFinEquiv (Sum.inl p)⟩
    · apply U.injective
      funext i
      obtain ⟨t,v,p⟩ := i
      simpa [join] using congrFun h ⟨t,v,finSumFinEquiv (Sum.inr p)⟩
  have sur : Function.Surjective join := by
    intro y
    refine ⟨(T.symm (fun i => y ⟨i.1,i.2.1,finSumFinEquiv (Sum.inl i.2.2)⟩),
      U.symm (fun i => y ⟨i.1,i.2.1,finSumFinEquiv (Sum.inr i.2.2)⟩)),?_⟩
    funext i
    obtain ⟨t,v,p⟩ := i
    obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective p
    cases p <;> simp [join]
  have mult := rationalLieMultiplicity W ρ (fun t => a t + a (c t))
    (LinearEquiv.ofBijective join ⟨inj,sur⟩) (by
      intro t r p x
      change (fun v => join (ρ r x) ⟨t,v,p⟩) = W r t *ᵥ (fun v => join x ⟨t,v,p⟩)
      obtain ⟨p,rfl⟩ := finSumFinEquiv.surjective p
      cases p with
      | inl p => simpa [join] using hT t r p x
      | inr p => simpa [join] using hU t r p x) e he s
  have hm := e.finrank_eq
  rw [Module.finrank_baseChange,Module.finrank_prod] at hm
  have dim : finrank ℚ M = 2*g := by simpa [two_mul] using hm
  letI := Module.Finite.of_restrictScalars_finite ℚ D M
  change a s + a (c s) = finrank D M * n at mult
  rw [mult, mul_comm _ (finrank ℚ D), ← mul_assoc, finrank_mul_finrank ℚ D M, dim]

end Q484.Curve
