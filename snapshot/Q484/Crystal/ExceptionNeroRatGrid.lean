import Mathlib

namespace Q484.Crystal
open MvPolynomial

variable {I E : Type} [Finite I] [Field E] [CharZero E]

theorem neroGridZero (d : I → ℕ) (nodes : ∀ i, Fin (d i + 1) ↪ E)
    (P : MvPolynomial I E) (hd : ∀ i, P.degreeOf i ≤ d i)
    (hz : ∀ b : ∀ i, Fin (d i + 1), eval (fun i => nodes i (b i)) P = 0) :
    P = 0 := by
  classical
  apply eq_zero_of_eval_zero_at_prod_finset P (fun i => Finset.univ.image (nodes i))
  · intro i
    rw [Finset.card_image_of_injective _ (nodes i).injective, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (hd i)
  · intro w hw
    have ex (i : I) : ∃ b, nodes i b = w i := by
      obtain ⟨b, _, he⟩ := Finset.mem_image.mp (hw i)
      exact ⟨b, he⟩
    choose b hb using ex
    rw [← _root_.funext hb]
    exact hz b

/-- Rational input identities specialize to every extension point, with
one more distinct rational test node than the degree bound in each axis. -/
theorem exceptionNeroRatGrid (d : I → ℕ) (nodes : ∀ i, Fin (d i + 1) ↪ ℚ)
    (T U : MvPolynomial I ℚ) (hd : ∀ i, (T - U).degreeOf i ≤ d i)
    (h : ∀ b : ∀ i, Fin (d i + 1),
      eval (fun i => nodes i (b i)) T = eval (fun i => nodes i (b i)) U)
    (z : I → E) :
    eval₂Hom (Rat.castHom E) z T = eval₂Hom (Rat.castHom E) z U := by
  have eq : T - U = 0 := neroGridZero d nodes _ hd (fun b => by rw [map_sub, h b, sub_self])
  rw [sub_eq_zero.mp eq]

/-- The comparison polynomial may already have coefficients in the target field. -/
theorem exceptionNeroRatGridMixed (d : I → ℕ) (nodes : ∀ i, Fin (d i + 1) ↪ ℚ)
    (T : MvPolynomial I ℚ) (U : MvPolynomial I E)
    (hd : ∀ i, (MvPolynomial.map (Rat.castHom E) T - U).degreeOf i ≤ d i)
    (h : ∀ b : ∀ i, Fin (d i + 1),
      eval₂Hom (Rat.castHom E) (fun i => (nodes i (b i) : E)) T =
        eval (fun i => (nodes i (b i) : E)) U)
    (z : I → E) : eval₂Hom (Rat.castHom E) z T = eval z U := by
  let e : ∀ i, Fin (d i + 1) ↪ E := fun i =>
    ⟨fun j => (nodes i j : E), fun a b he => (nodes i).injective (Rat.cast_injective he)⟩
  have hm (w : I → E) : eval w (MvPolynomial.map (Rat.castHom E) T) =
      eval₂Hom (Rat.castHom E) w T := by
    rw [← eval₂_eq_eval_map] <;> rfl
  have eq : MvPolynomial.map (Rat.castHom E) T - U = 0 := by
    refine neroGridZero d e _ hd ?_
    intro b
    rw [map_sub, hm]
    exact sub_eq_zero.mpr (h b)
  rw [← hm, sub_eq_zero.mp eq]

#print axioms exceptionNeroRatGrid
#print axioms exceptionNeroRatGridMixed
end Q484.Crystal
