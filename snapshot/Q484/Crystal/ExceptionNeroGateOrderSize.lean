import Q484.Crystal.ExceptionNeroJointWord

namespace Q484.Crystal
variable {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

theorem exceptionNeroGateOrderSize (d h r e b : I → ℕ)
    (count : ∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=4*d i) :
    ∃ σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
        Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin (∑ i, 4*d i),
      ∀ i : I, Fintype.card {j // Sum.elim Sigma.fst Sigma.fst (σ.symm j).1 = i} = 4*d i := by
  classical
  let X := Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
    Fin (neroPadSize (neroJointSizes h r e) a)
  let port : X → I := fun x => Sum.elim Sigma.fst Sigma.fst x.1
  have fiber (i : I) : (∑ x : X, if port x = i then 1 else 0 : ℕ) = 4*d i := by
    unfold port
    rw [Fintype.sum_sigma,Fintype.sum_sum_type]
    rw [Fintype.sum_sigma,Fintype.sum_sigma,← Finset.sum_add_distrib]
    trans ∑ j : I, if j = i then 4*d j else 0
    · refine Finset.sum_congr rfl fun j _ => ?_
      change (∑ a : (Fin (h j) ⊕ Fin (r j)) ⊕ Unit,
          ∑ _ : Fin (neroActiveSize (e j) a), if j = i then (1 : ℕ) else 0) +
        (∑ _ : Fin (b j), ∑ _ : Fin 2, if j = i then (1 : ℕ) else 0) = _
      by_cases hij : j = i
      · simp only [if_pos hij, Fintype.sum_sum_type, Fintype.sum_unique]
        change (∑ _ : Fin (h j), ∑ _ : Fin 4, (1 : ℕ)) +
          (∑ _ : Fin (r j), ∑ _ : Fin 4, (1 : ℕ)) +
          (∑ _ : Fin (e j), (1 : ℕ)) +
          (∑ _ : Fin (b j), ∑ _ : Fin 2, (1 : ℕ)) = 4*d j
        simpa [mul_comm] using (count j).2
      · simp [hij]
    · simp
  have total : Fintype.card X = ∑ i, 4*d i := by
    calc
      _ = ∑ x : X, ∑ i : I, if port x = i then (1 : ℕ) else 0 := by simp
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => fiber i
  let σ := Fintype.equivFinOfCardEq total
  refine ⟨σ,fun i => ?_⟩
  change Fintype.card {j // port (σ.symm j) = i} = 4*d i
  simpa [Fintype.card_subtype, Finset.sum_boole] using
    (Equiv.sum_comp σ.symm (fun x => if port x = i then (1 : ℕ) else 0)).trans (fiber i)

#print axioms exceptionNeroGateOrderSize
end Q484.Crystal
