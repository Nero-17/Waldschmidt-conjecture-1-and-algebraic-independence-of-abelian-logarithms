import Q484.Crystal.ExceptionNeroFourDrop

namespace Q484.Crystal
open scoped Matrix

def neroDropCubics (K : Type) [Field K] :
    Set ({M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K) :=
  {f | ∃ (v : Option (Fin 4) → Fin 2 → K) (s : Finset (Option (Fin 4)))
      (p : Option (Fin 4) → Fin 2), s.card = 3 ∧
      f = fun g => ∏ k ∈ s, g.val.mulVec (v k) (p k)}

theorem exceptionNeroDropInverse {K : Type} [Field K] [CharZero K]
    (p q : Fin 4 → K × K) (h : (exceptionFourMatrix p q).det ≠ 0)
    (a b : ℕ) (hab : a + b = 3) :
    ∃ r s : Fin 5 → K,
      (∀ u : Fin 2 → K, fourPolarRead p q r (fun _ => u) = u 0^a*u 1^b*u 0) ∧
      (∀ u : Fin 2 → K, fourPolarRead p q s (fun _ => u) = u 0^a*u 1^b*u 1) ∧
      ∀ (v : Fin 4 → Fin 2 → K) (j : Fin 2),
        (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
          ((g.val)⁻¹).mulVec ![fourPolarRead p q r (fun i => g.val.mulVec (v i)),
            fourPolarRead p q s (fun i => g.val.mulVec (v i))] j) ∈
          Submodule.span K (neroDropCubics K) := by
  obtain ⟨r, s, hr, hs, hd⟩ := exceptionNeroFourDrop p q h a b hab
  refine ⟨r, s, hr, hs, ?_⟩
  intro v j
  let w : Option (Fin 4) → Fin 2 → K := fun t =>
    Option.elim t (if j = 0 then ![0, -1] else ![1, 0]) v
  have inc : neroCubicRemainders w ⊆ neroDropCubics K := by
    rintro f ⟨t, k, ht, he⟩
    refine ⟨w, t, k, ?_, he⟩
    simp only [Fintype.card_option, Fintype.card_fin] at ht
    omega
  have hm := (Submodule.span_mono (R := K) inc) (hd w)
  convert hm using 1
  funext g
  rw [Matrix.inv_def, g.property, Ring.inverse_eq_inv, inv_one, one_smul]
  fin_cases j <;>
    simp [w, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

#print axioms exceptionNeroDropInverse
end Q484.Crystal
