import Q484.Crystal.ExceptionNeroCurve
import Q484.Crystal.ExceptionNeroExtract
import Q484.Crystal.ExceptionNeroRank

namespace Q484.Crystal
open Polynomial
variable {K : Type} [Field K]

/-- The leading matrix is rank one while the entire affine line has determinant one.
This extracts every top coefficient in the presence of all lower types. -/
theorem exceptionNeroPeterTop {n : ℕ} (nodes : Fin (n+1) ↪ K)
    (hb : ∀ j : Fin (n+1), (n.choose j.val : K) ≠ 0)
    (c : ∀ d : ℕ, Fin (d+1) → Fin (d+1) → K)
    (h : ∀ M : Matrix (Fin 2) (Fin 2) K, M.det = 1 →
      ∑ d : Fin (n+1), ∑ i : Fin (d.val+1), ∑ j : Fin (d.val+1),
        fourPeterEntry M d.val i.val j.val * c d.val i j = 0) :
    ∀ i j, c n i j = 0 := by
  classical
  apply fourNeroRank nodes nodes.injective hb
  intro z y
  choose p hp hc he using fun (d : ℕ) (i j : Fin (d+1)) =>
    exceptionNeroCurve z y d i.val j.val (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  let A := Σ d : Fin (n+1), Fin (d.val+1) × Fin (d.val+1)
  let P : A → Polynomial K := fun a => p a.1.val a.2.1 a.2.2
  let C' : A → K := fun a => c a.1.val a.2.1 a.2.2
  have hP : ∀ a, (P a).natDegree ≤ n := fun a =>
    (hp _ _ _).trans (Nat.le_of_lt_succ a.1.isLt)
  have hz : ∀ t : K, ∑ a, C' a * (P a).eval t = 0 := by
    intro t
    have hd : (!![t,t*y-1;t*z+1,t*z*y+y-z] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
      rw [Matrix.det_fin_two]; simp; ring
    simp only [A, Fintype.sum_sigma, Fintype.sum_prod_type, C', P, he]
    simpa only [mul_comm] using h _ hd
  have eq := exceptionNeroExtract nodes P hP C' hz
  simp only [A, Fintype.sum_sigma, Fintype.sum_prod_type, C', P] at eq
  rw [Finset.sum_eq_single (Fin.last n)] at eq
  · simpa only [Fin.val_last, hc, mul_comm] using eq
  · intro d _ hne
    have hd : d.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ d.isLt)
      (fun heq => hne (Fin.ext heq))
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [coeff_eq_zero_of_natDegree_lt ((hp d.val i j).trans_lt hd), mul_zero]
  · simp

#print axioms exceptionNeroPeterTop
end Q484.Crystal
