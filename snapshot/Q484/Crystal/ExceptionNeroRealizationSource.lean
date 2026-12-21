import Q484.Crystal.ExceptionNeroFirstRealization

namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
noncomputable section
open scoped Classical
variable {I J : Type} {k d : ℕ}
local notation "M₂" => Matrix (Fin 2) (Fin 2)
local notation "P" => MvPolynomial (I × Fin 5) ℚ

def sourceShears (i : I) : M₂ P :=
  !![1, X (i,0); 0, 1] * !![1, 0; X (i,1), 1] * !![1, X (i,2); 0, 1] *
    !![1, 0; X (i,3), 1] * !![1, X (i,4); 0, 1]

theorem sourceShears_eval {F : Type} [Field F] (τ : ℚ →+* F) (z : I × Fin 5 → F) (i : I) :
    (sourceShears i).map (eval₂Hom τ z) = fiveShears (fun j => z (i,j)) := by
  have up (j : Fin 5) : (!![1, X (i,j); 0, 1] : M₂ P).map (eval₂Hom τ z) =
      upperShear (z (i,j)) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [upperShear]
  have lo (j : Fin 5) : (!![1, 0; X (i,j), 1] : M₂ P).map (eval₂Hom τ z) =
      lowerShear (z (i,j)) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [lowerShear]
  simp only [sourceShears, fiveShears, Matrix.map_mul, up, lo]

variable (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    (B : I × Fin 4 → M₂ ℚ)

def sourceT : Matrix (Fin d) (Fin d) P :=
  physical w first (fun l => (B l).map C * sourceShears l.1 * ((B l)⁻¹).map C) e

theorem sourceT_eval {F : Type} [Field F] (τ : ℚ →+* F) (z : I × Fin 5 → F) :
    (sourceT w first e B).map (eval₂Hom τ z) =
      physical w first (fun l => (B l).map τ * fiveShears (fun j => z (l.1,j)) *
        ((B l)⁻¹).map τ) e := by
  have hc (M : M₂ ℚ) : (M.map (C : ℚ →+* P)).map (eval₂Hom τ z) = M.map τ := by
    ext r s
    simp
  ext r s
  simp only [sourceT, physical, Matrix.map_apply, Matrix.of_apply]
  cases e.symm r with
  | inl u => cases e.symm s <;> simp [block]
  | inr t =>
    obtain ⟨l,a⟩ := t
    cases e.symm s with
    | inl u => simp [block]
    | inr t =>
      obtain ⟨m,b⟩ := t
      by_cases h : l = m
      · simp only [block, if_pos h]
        exact congrArg (fun M : M₂ F => M a b)
          (show (((B (original w first m)).map (C : ℚ →+* P) *
            sourceShears (original w first m).1 *
            ((B (original w first m))⁻¹).map C).map (eval₂Hom τ z)) =
            (B (original w first m)).map τ * fiveShears (fun j => z ((original w first m).1,j)) *
            ((B (original w first m))⁻¹).map τ by
              rw [Matrix.map_mul, Matrix.map_mul, hc, hc, sourceShears_eval])
      · simp [block, h]

theorem sourceRealization (hB : ∀ l, (B l).det ≠ 0) :
    firstRealization w first e (fun l => (B l).map (Rat.castHom ℂ)) (sourceT w first e B) := by
  intro z
  refine ⟨z, _, sourceT_eval w first e B (Rat.castHom ℂ) z, fun l => ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.map_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB l)), Matrix.map_one, mul_one] <;> simp

end
end Q484.Crystal.NeroFirstCopy
