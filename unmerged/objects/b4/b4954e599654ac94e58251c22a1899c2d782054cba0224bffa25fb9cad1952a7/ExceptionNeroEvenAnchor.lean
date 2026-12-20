import Q484.Crystal.ExceptionNeroEvenNonzero
import Q484.Crystal.ShearDegree
import Q484.Crystal.ExceptionNeroRatGrid

namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial

/-- A single finite natural grid tests a joint polynomial in all the even
coordinates. The grid size is chosen from the pulled-back polynomial. -/
theorem exceptionNeroEvenAnchor {k : Type} [Field k] [CharZero k] {s : ℕ}
    (p : MvPolynomial (Fin s × Fin 3) k) (hp : p ≠ 0) :
    ∃ a : Fin s → Fin 5 → ℕ,
      eval (neroEvenEntry (fun i => fiveShears (fun j => (a i j : k)))) p ≠ 0 := by
  classical
  obtain ⟨B,hd,hv⟩ := neroEvenNonzero p hp
  choose z hz using fun i => fiveShears_surj (B i) (hd i)
  choose P _ eP using fiveShears_degree k
  let U (i : Fin s) (r c : Fin 2) : MvPolynomial (Fin s × Fin 5) k :=
    aeval (fun j => X (i,j)) (P r c)
  let V (t : Fin s × Fin 3) :=
    ![U t.1 0 0 * U t.1 0 0, U t.1 0 0 * U t.1 0 1, U t.1 0 0 * U t.1 1 0] t.2
  let Q := aeval V p
  have ev (x : Fin s × Fin 5 → k) :
      eval x Q = eval (neroEvenEntry (fun i => fiveShears (fun j => x (i,j)))) p := by
    have hu (i : Fin s) (r c : Fin 2) :
        eval x (U i r c) = fiveShears (fun j => x (i,j)) r c := by
      have h : (aeval x : MvPolynomial (Fin s × Fin 5) k →ₐ[k] k).comp
          (aeval (fun j : Fin 5 => X (i,j))) = aeval (fun j => x (i,j)) := by
        ext j
        simp
      exact (DFunLike.congr_fun h (P r c)).trans (eP r c (fun j => x (i,j)))
    have h : (aeval x : MvPolynomial (Fin s × Fin 5) k →ₐ[k] k).comp (aeval V) =
        aeval (neroEvenEntry (fun i => fiveShears (fun j => x (i,j)))) := by
      ext t
      rcases t with ⟨i,j⟩
      fin_cases j <;> simp [V, neroEvenEntry,hu]
    exact DFunLike.congr_fun h p
  by_contra! he
  let d := fun i => Q.degreeOf i
  let nodes : ∀ i, Fin (d i+1) ↪ k := fun _ =>
    ⟨fun j => (j.val : k), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  have zero : Q = 0 := by
    refine neroGridZero d nodes Q (fun _ => le_rfl) ?_
    intro b
    rw [ev]
    exact he (fun i j => (b (i,j)).val)
  have e := ev (fun a => z a.1 a.2)
  rw [zero,map_zero] at e
  apply hv
  simpa only [hz] using e.symm

#print axioms exceptionNeroEvenAnchor
end Q484.Crystal

