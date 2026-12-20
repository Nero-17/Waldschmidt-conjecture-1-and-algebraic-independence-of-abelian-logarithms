import Mathlib

namespace Q484.Mixed
open Filter MvPolynomial

variable {L Vars ι : Type} [Field L] [NumberField L]

private theorem fixedScalarArch (c : L) :
    ∀ᶠ m : ℕ in atTop, ∀ ψ : L →+* ℂ, ‖ψ c‖ ≤ (m:ℝ) := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ ≤ (m:ℝ) := by
    apply eventually_all.mpr
    intro σ
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖σ c‖)
  exact h.mono fun _ hm ψ => hm ψ.toRatAlgHom

private theorem fixedPolyArch (f : MvPolynomial Vars L) (bound : ℕ) :
    ∃ A : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {K : Type} [Field K] [Algebra L K]
      (ψ : K →+* ℂ) (x : Vars → ℤ), (∀ a, |(x a : ℝ)| ≤ (m:ℝ)^bound) →
      ‖ψ (eval (fun a => (x a : K)) (MvPolynomial.map (algebraMap L K) f))‖ ≤ (m:ℝ)^A := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1, ?_⟩
    filter_upwards [fixedScalarArch c] with m hm
    intro K _ _ ψ x hx
    rw [map_C, eval_C, pow_one]
    exact hm (ψ.comp (algebraMap L K))
  | add f g hf hg =>
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := hg
    refine ⟨max i j + 1, ?_⟩
    filter_upwards [hi,hj,eventually_ge_atTop 2] with m h₁ h₂ hm
    intro K _ _ ψ x hx
    have h2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have h : (1:ℝ) ≤ m := by linarith
    simp only [map_add]
    refine (norm_add_le _ _).trans ((add_le_add
      ((h₁ ψ x hx).trans (pow_le_pow_right₀ h (le_max_left i j)))
      ((h₂ ψ x hx).trans (pow_le_pow_right₀ h (le_max_right i j)))).trans ?_)
    rw [pow_succ, ← mul_two]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  | mul_X f a hf =>
    obtain ⟨i,hi⟩ := hf
    refine ⟨i + bound, ?_⟩
    filter_upwards [hi] with m h
    intro K _ _ ψ x hx
    simp only [map_mul, map_X, eval_X, map_intCast, norm_mul, Complex.norm_intCast, pow_add]
    exact mul_le_mul (h ψ x hx) (hx a) (abs_nonneg _) (by positivity)

/-- Section 3.6. Uniform in the extension field, its embedding and the grid. -/
theorem fixedTensorArch [Fintype ι] (H : ι → MvPolynomial Vars L) (h₀ : ι → L) (bound : ℕ) :
    ∃ A : ℕ, ∀ᶠ m : ℕ in atTop, ∀ {K : Type} [Field K] [Algebra L K] (ψ : K →+* ℂ),
      (∀ j, ‖ψ (algebraMap L K (h₀ j))‖ ≤ (m:ℝ)^A) ∧
      ∀ x : Vars → ℤ, (∀ a, |(x a : ℝ)| ≤ (m:ℝ)^bound) → ∀ j,
      ‖ψ (eval (fun a => (x a : K)) (MvPolynomial.map (algebraMap L K) (H j)))‖ ≤ (m:ℝ)^A := by
  classical
  choose t ht using fun j => fixedPolyArch (H j) bound
  refine ⟨Finset.univ.sup t + 1, ?_⟩
  filter_upwards [eventually_all.mpr ht, eventually_all.mpr (fun j => fixedScalarArch (h₀ j)),
    eventually_ge_atTop 1] with m hp hc hm
  intro K _ _ ψ
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · intro j
    refine (hc j (ψ.comp (algebraMap L K))).trans ?_
    simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ Finset.univ.sup t + 1 by omega)
  · intro x hx j
    exact (hp j ψ x hx).trans (pow_le_pow_right₀ h
      ((Finset.le_sup (f := t) (Finset.mem_univ j)).trans (Nat.le_succ _)))

#print axioms fixedTensorArch
end Q484.Mixed
