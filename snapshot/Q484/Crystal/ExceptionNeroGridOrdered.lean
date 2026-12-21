import Q484.Crystal.ExceptionNeroGridKernel
import Q484.Crystal.ShearDegree

namespace Q484.Crystal
open MvPolynomial

variable {I L U : Type}

theorem exceptionNeroGridOrdered (n : ℕ) (labels : Finset L) (c : L → ℂ)
    (i : L → Fin n → I) (r s : L → Fin n → Fin 2) :
    ∃ P : MvPolynomial (I × Fin 5) ℂ, P.totalDegree ≤ 5*n ∧
      ∀ z, eval z P = ∑ l ∈ labels, c l *
        ∏ j : Fin n, (neroGridShears z (i l j)).val (r l j) (s l j) := by
  classical
  choose p hd he using fiveShears_degree ℂ
  let q (l : L) (j : Fin n) : MvPolynomial (I × Fin 5) ℂ :=
    rename (fun a => (i l j, a)) (p (r l j) (s l j))
  have hq (l : L) (j : Fin n) : (q l j).totalDegree ≤ 5 :=
    (totalDegree_rename_le _ _).trans (hd _ _)
  refine ⟨∑ l ∈ labels, C (c l) * ∏ j, q l j, ?_, ?_⟩
  · apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun l _ => ?_
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hq l j)
  · intro z
    simp only [map_sum, map_mul, map_prod, eval_C, q, eval_rename, he, neroGridShears,
      Function.comp_def]

theorem exceptionNeroGridOrderedRead [AddCommGroup U] [Module ℂ U]
    (n : ℕ) (labels : Finset L) (c : U → L → ℂ)
    (i : L → Fin n → I) (r s : L → Fin n → Fin 2)
    (ρ : (I → NeroSL ℂ) → Module.End ℂ U) (φ : U →ₗ[ℂ] ℂ)
    (read : ∀ x M, φ (ρ M x) = ∑ l ∈ labels, c x l *
      ∏ j : Fin n, (M (i l j)).val (r l j) (s l j)) (x : U) :
    ∃ P : MvPolynomial (I × Fin 5) ℂ, P.totalDegree ≤ 5*n ∧
      ∀ z, eval z P = φ (ρ (neroGridShears z) x) := by
  obtain ⟨P, hd, he⟩ := exceptionNeroGridOrdered n labels (c x) i r s
  exact ⟨P, hd, fun z => (he z).trans (read x _).symm⟩

#print axioms exceptionNeroGridOrdered
#print axioms exceptionNeroGridOrderedRead
end Q484.Crystal
