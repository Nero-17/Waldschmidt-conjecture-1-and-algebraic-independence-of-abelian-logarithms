import Q484.Crystal.ExceptionNeroMod

namespace Q484.Crystal
open scoped Matrix
variable {I A C Γ : Type} [Fintype I] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The full Galois image can be larger. Restrict to actual elements with
the CM blocks fixed and with all isogenous slots transformed together. -/
theorem exceptionNeroModImage (n : I → ℕ) (hn : ∀ i, n i < ℓ)
    (ρ : Γ → I → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (fixed : Γ → C → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (slot : Γ → A → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (label : A → I) (R : A → Matrix (Fin 2) (Fin 2) (ZMod ℓ))
    (hr : ∀ a, (R a).det ≠ 0)
    (intertwine : ∀ γ a, slot γ a * R a = R a * ρ γ (label a))
    (image : ∀ M : I → NeroSL (ZMod ℓ), ∃ γ : Γ,
      (∀ i, ρ γ i = (M i).val) ∧ (∀ c, fixed γ c = 1)) :
    Submodule.span (ZMod ℓ) (Set.range (fun γ : {γ : Γ //
        (∀ i, (ρ γ i).det = 1) ∧ (∀ c, fixed γ c = 1) ∧
        (∀ a, slot γ a = R a * ρ γ (label a) * (R a)⁻¹)} =>
      fun j : ∀ i, NeroPeterIndex (n i) =>
        ∏ i, fourPeterEntry (ρ γ.val i) (j i).1.val (j i).2.1.val (j i).2.2.val)) = ⊤ := by
  let S := {γ : Γ // (∀ i, (ρ γ i).det = 1) ∧ (∀ c, fixed γ c = 1) ∧
    (∀ a, slot γ a = R a * ρ γ (label a) * (R a)⁻¹)}
  let G : S → I → NeroSL (ZMod ℓ) := fun γ i => ⟨ρ γ.val i, γ.property.1 i⟩
  have surj : Function.Surjective G := by
    intro M
    obtain ⟨γ, hγ, hc⟩ := image M
    have hd (i : I) : (ρ γ i).det = 1 := by
      rw [hγ i]
      exact (M i).property
    have hs (a : A) : slot γ a = R a * ρ γ (label a) * (R a)⁻¹ := by
      rw [← intertwine γ a, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr a)), Matrix.mul_one]
    refine ⟨⟨γ, hd, hc, hs⟩, ?_⟩
    funext i
    exact Subtype.ext (hγ i)
  exact exceptionNeroModGroup n hn G surj

#print axioms exceptionNeroModImage
end Q484.Crystal
