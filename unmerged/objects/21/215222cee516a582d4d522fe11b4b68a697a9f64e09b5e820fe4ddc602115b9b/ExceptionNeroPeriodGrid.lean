import Q484.Crystal.ExceptionNeroPeriod
import Q484.Crystal.ExceptionNeroShears

namespace Q484.Crystal
open Q484.General MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
variable {I L J κ : Type} [Fintype I] [Fintype J]

theorem exceptionNeroPeriodGrid
    (T : MvPolynomial (I × Fin 5) ℚ) (d : I → ℕ)
    (R : L → I → M₂) (coef : J → ℂ) (label : J → L)
    (x y : J → ∀ i, Fin (d i) → Fin 2)
    (grid : ∀ b : I × Fin 5 → ℕ,
      eval₂Hom (Rat.castHom ℂ) (fun k => (b k : ℂ)) T =
      ∑ j, coef j * ∏ i, tensorMatrix (d i)
        (R (label j) i * (neroNatShears b i).val * (R (label j) i)⁻¹)
        (x j i) (y j i)) (z : I × Fin 5 → ℂ) :
    eval₂Hom (Rat.castHom ℂ) z T =
      ∑ j, coef j * ∏ i, tensorMatrix (d i)
        (R (label j) i * fiveShears (fun r => z (i,r)) * (R (label j) i)⁻¹)
        (x j i) (y j i) := by
  let P : MvPolynomial (I × Fin 2 × Fin 2) ℂ :=
    ∑ j, C (coef j) * ∏ i, tensorMatrix (d i)
      ((R (label j) i).map C * Matrix.of (fun a b => X (i,a,b)) *
        ((R (label j) i)⁻¹).map C) (x j i) (y j i)
  obtain ⟨Q,hQ⟩ := neroShearPullback P
  have he (w : I × Fin 5 → ℂ) : eval w Q =
      ∑ j, coef j * ∏ i, tensorMatrix (d i)
        (R (label j) i * fiveShears (fun r => w (i,r)) * (R (label j) i)⁻¹)
        (x j i) (y j i) := by
    rw [hQ]
    simp only [P, tensorMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      map_sum, map_prod, map_mul, eval_C, eval_X]
  have hm (w : I × Fin 5 → ℂ) : eval w (MvPolynomial.map (Rat.castHom ℂ) T) =
      eval₂Hom (Rat.castHom ℂ) w T := by
    rw [← eval₂_eq_eval_map] <;> rfl
  have eq : MvPolynomial.map (Rat.castHom ℂ) T = Q := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : ℂ)))
      (fun _ => by
        rw [← Set.image_univ]
        exact Set.infinite_univ.image (Nat.cast_injective (R := ℂ)).injOn)
    intro w hw
    choose b hb using fun k => hw k (Set.mem_univ k)
    have eb : (fun k => (b k : ℂ)) = w := _root_.funext hb
    rw [← eb, hm, he]
    exact grid b
  rw [← hm, eq, he]

#print axioms exceptionNeroPeriodGrid
end Q484.Crystal
