import Q484.Crystal.ExceptionNeroSquareNode

namespace Q484.Crystal
open Q484.General Q484.MixedSlots MvPolynomial

theorem exceptionNeroSquareNodeRead {d₀ : ℕ} {F : Type} [Field F] [CharZero F]
    (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (P : Fin 3 → Matrix (Fin 2) (Fin d₀) ℚ)
    (hp : ∀ i j, P i * E j = if i = j then 1 else 0)
    (σ : F →+* ℂ) (D : Matrix (Fin d₀) (Fin d₀) ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hD : ∀ i, D * (E i).map (Rat.castHom ℂ) = (E i).map (Rat.castHom ℂ) * U)
    (α : Fin 3 → F) (V : Fin 3 → Fin d₀ → F) (v : Fin 3 → Fin 2 → F)
    (hV : ∀ i, σ ∘ V i = ((E i).map (Rat.castHom ℂ)).mulVec (σ ∘ v i))
    (e₀ : (Fin 2 → Fin d₀) → F)
    (he : ∀ w, e₀ w = ∑ a, α a * (V a (w 0) * V a (w 1))) :
    ∀ z w, slotPolynomialSample 2 (neroSquareNode F E P) e₀ σ D z w =
      ∑ a, σ (α a) *
        ((((E a).map (Rat.castHom ℂ) * U).mulVec
          ((fiveShears (fun j => z (a,j))).mulVec (σ ∘ v a))) (w 0) *
         (((E a).map (Rat.castHom ℂ) * U).mulVec
          ((fiveShears (fun j => z (a,j))).mulVec (σ ∘ v a))) (w 1)) := by
  intro z
  have init : σ ∘ e₀ = ∑ a, σ (α a) •
      (fun w : Fin 2 → Fin d₀ => ∏ i, (σ ∘ V a) (w i)) := by
    funext w
    simp only [Function.comp_apply, he, map_sum, map_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two]
  let y := fun a => ((E a).map (Rat.castHom ℂ) * U).mulVec
    ((fiveShears (fun j => z (a,j))).mulVec (σ ∘ v a))
  have eq : slotPolynomialSample 2 (neroSquareNode F E P) e₀ σ D z =
      ∑ a, σ (α a) • (fun w : Fin 2 → Fin d₀ => ∏ i, y a (w i)) := by
    rw [slotPolynomialSample, init, map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul]
    apply congrArg (fun u : (Fin 2 → Fin d₀) → ℂ => σ (α a) • u)
    change (tensorMatrix 2 (D * (neroSquareNode F E P).map (eval₂Hom σ z))).mulVec
      (fun w => ∏ i, (σ ∘ V a) (w i)) = _
    have reduction : (D * (neroSquareNode F E P).map (eval₂Hom σ z)).mulVec
        (σ ∘ V a) = y a := by
      unfold y
      rw [hV, Matrix.mulVec_mulVec, Matrix.mul_assoc, exceptionNeroSquareNode E P hp σ z a,
        ← Matrix.mul_assoc, hD, Matrix.mulVec_mulVec]
    rw [tensorMatrix_pure, reduction]
  intro w
  rw [eq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_two, y]

#print axioms exceptionNeroSquareNodeRead
end Q484.Crystal
