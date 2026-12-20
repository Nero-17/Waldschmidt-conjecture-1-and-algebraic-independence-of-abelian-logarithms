import Q484.Crystal.ExceptionFourEdge
namespace Q484.Crystal
open Finset
variable {R β γ : Type} [CommRing R] {t j h : ℕ}

def fourEdgeEps (i k : Fin 2) : R :=
  if i = k then 0 else if i = 0 then 1 else -1

def fourEdgeSign (a : Fin 2) : R := if a = 0 then -1 else 1

theorem fourEdgeEpsilon (u v : Fin 2 → R) (i k : Fin 2) :
    (u 0 * v 1 - v 0 * u 1) * fourEdgeEps i k =
      u i * v k - v i * u k := by
  fin_cases i <;> fin_cases k <;> simp [fourEdgeEps] <;> ring

theorem fourEdgeExpansion [Fintype γ] (u v : Fin 2 → R)
    (x : ((Fin h × Fin 2) ⊕ γ) → Fin 2) :
    (u 0 * v 1 - v 0 * u 1) ^ h *
      ((∏ e : Fin h, (fourEdgeEps (x (.inl (e,0))) (x (.inl (e,1))) : R)) *
        ∏ a : γ, u (x (.inr a))) =
    ∑ δ : Fin h → Fin 2, (∏ e, (fourEdgeSign (δ e) : R)) *
      ∏ a, fourEdgeEntry u v δ a (x a) := by
  classical
  let f := fun (e : Fin h) (a : Fin 2) => (fourEdgeSign a : R) *
    ∏ r : Fin 2, (if r = a then v else u) (x (.inl (e,r)))
  have one (e : Fin h) : (u 0 * v 1 - v 0 * u 1) *
      fourEdgeEps (x (.inl (e,0))) (x (.inl (e,1))) = ∑ a, f e a := by
    rw [fourEdgeEpsilon]
    simp [Fin.sum_univ_two, Fin.prod_univ_two, f, fourEdgeSign]
    <;> ring
  have ep := Finset.prod_congr (s₁ := univ) rfl (fun e _ => one e)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.prod_sum] at ep
  rw [← mul_assoc, ep, Finset.sum_mul]
  refine sum_congr rfl fun δ _ => ?_
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [f, prod_mul_distrib, fourEdgeEntry, Sum.elim_inl, Sum.elim_inr, mul_assoc]

/-- The coefficient tensor is arbitrary. It suffices to factor each evaluation
at the two moving-basis vectors into the four-slot factors and a remainder. -/
theorem fourEdgeContraction [Fintype γ] [DecidableEq γ]
    (p : ((Fin h × Fin 2) ⊕ γ) ≃ ((Fin (t-j) × Fin 4) ⊕ β))
    (u v : Fin 2 → R) (L : R)
    (F : Fin (t-j) → (Fin 4 → Fin 2 → R) → R)
    (diag : ∀ i, L ∣ F i (fun _ => u))
    (A : (((Fin h × Fin 2) ⊕ γ) → Fin 2) → R)
    (c : (Fin h → Fin 2) → R)
    (eval : ∀ δ : Fin h → Fin 2,
      (∑ x, A x * ∏ a, fourEdgeEntry u v δ a (x a)) =
        c δ * ∏ i : Fin (t-j), F i (fun r => fourEdgeEntry u v δ (p.symm (.inl (i,r))))) :
    L ^ (t - min t (j+h)) ∣ (u 0 * v 1 - v 0 * u 1)^h *
      ∑ x, A x * ((∏ e : Fin h, (fourEdgeEps (x (.inl (e,0))) (x (.inl (e,1))) : R)) *
        ∏ a : γ, u (x (.inr a))) := by
  classical
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm ((u 0 * v 1 - v 0 * u 1)^h) (A _) _, fourEdgeExpansion,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro δ _
  simp_rw [mul_left_comm (A _) (∏ e, (fourEdgeSign (δ e) : R)) _]
  rw [← Finset.mul_sum, eval]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (fourEdgePower p δ u v L F diag) _) _

#print axioms fourEdgeExpansion
#print axioms fourEdgeContraction
end Q484.Crystal

