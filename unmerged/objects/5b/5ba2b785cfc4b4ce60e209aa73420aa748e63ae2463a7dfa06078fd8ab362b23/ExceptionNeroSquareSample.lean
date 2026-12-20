import Q484.Crystal.ExceptionNeroSquareBasis
import Q484.MixedSlots.PolynomialH

namespace Q484.Crystal
open Q484.General Q484.MixedSlots MvPolynomial

theorem exceptionNeroSquareSample {d₀ : ℕ} {ι F₀ : Type} [Field F₀]
    (K₀ : Matrix (Fin d₀) (Fin d₀) (MvPolynomial ι F₀))
    (e₀ : (Fin 2 → Fin d₀) → F₀) (σ : F₀ →+* ℂ)
    (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → F₀) (V : Fin 3 → Fin d₀ → F₀)
    (he : ∀ w, e₀ w = ∑ a, α a * (V a (w 0) * V a (w 1)))
    (image : ∀ z : ι → ℂ, ∀ a, ∃ u : Fin 2 → ℂ,
      (D * K₀.map (eval₂Hom σ z)).mulVec (σ ∘ V a) =
        ((E a).map (Rat.castHom ℂ)).mulVec u) :
    ∀ z, slotPolynomialSample 2 K₀ e₀ σ D z ∈ Submodule.span ℂ
      (Set.range fun t : Σ _ : Fin 3, Fin 3 =>
        fun i => (neroSquareBasis E t.1 t.2 i : ℂ)) := by
  intro z
  choose u hu using image z
  have init : σ ∘ e₀ = ∑ a, σ (α a) •
      (fun w : Fin 2 → Fin d₀ => ∏ i, (σ ∘ V a) (w i)) := by
    funext w
    simp only [Function.comp_apply, he, map_sum, map_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two]
  have eq : slotPolynomialSample 2 K₀ e₀ σ D z =
      ∑ a, σ (α a) • (fun w : Fin 2 → Fin d₀ =>
        ∏ i, ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w i)) := by
    rw [slotPolynomialSample, init, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
    apply congrArg (fun v : (Fin 2 → Fin d₀) → ℂ => σ (α a) • v)
    change (tensorMatrix 2 (D * K₀.map (eval₂Hom σ z))).mulVec
      (fun w => ∏ i, (σ ∘ V a) (w i)) = _
    rw [tensorMatrix_pure, hu a]
  rw [eq]
  have norm : (∑ a, σ (α a) • (fun w : Fin 2 → Fin d₀ =>
      ∏ i, ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w i))) =
      fun w => ∑ a, σ (α a) *
        (((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 0) *
         ((E a).map (Rat.castHom ℂ)).mulVec (u a) (w 1)) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two]
  rw [norm]
  exact exceptionNeroSquareBasis E (σ ∘ α) u

#print axioms exceptionNeroSquareSample
end Q484.Crystal
