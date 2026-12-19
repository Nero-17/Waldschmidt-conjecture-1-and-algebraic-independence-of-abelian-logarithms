import Q484.MixedSlots.ExactSpan

namespace Q484.Crystal
open Q484.MixedSlots Q484.General MvPolynomial
variable {d₀ : ℕ} {θ : Type}

noncomputable def neroSquareH (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (u : Fin 2 → ℂ) (w : Fin 2 → Fin d₀) : ℂ :=
  ∑ a, α a * (((E a).map (Rat.castHom ℂ)).mulVec u (w 0) *
    ((E a).map (Rat.castHom ℂ)).mulVec u (w 1))

private theorem neroSquareHSum (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (u : Fin 2 → ℂ) :
    neroSquareH E α u = ∑ a, α a • (fun w : Fin 2 → Fin d₀ =>
      ∏ i, ((E a).map (Rat.castHom ℂ)).mulVec u (w i)) := by
  funext w
  simp only [neroSquareH,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fin.prod_univ_two]

theorem exceptionNeroSquareSource (E : Fin 3 → Matrix (Fin d₀) (Fin 2) ℚ)
    (α : Fin 3 → ℂ) (u : Fin 2 → ℂ)
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (z : θ → ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : ∀ a, T.map (eval₂Hom (Rat.castHom ℂ) z) * (E a).map (Rat.castHom ℂ) =
      (E a).map (Rat.castHom ℂ) * M) :
    slotSource 2 T z (neroSquareH E α u) = neroSquareH E α (M.mulVec u) := by
  rw [neroSquareHSum,neroSquareHSum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  apply congrArg (fun v : (Fin 2 → Fin d₀) → ℂ => α a • v)
  change (tensorMatrix 2 (T.map (eval₂Hom (Rat.castHom ℂ) z))).mulVec
    (fun w => ∏ i, ((E a).map (Rat.castHom ℂ)).mulVec u (w i)) = _
  rw [tensorMatrix_pure,Matrix.mulVec_mulVec,hM,Matrix.mulVec_mulVec]

#print axioms exceptionNeroSquareSource
end Q484.Crystal
