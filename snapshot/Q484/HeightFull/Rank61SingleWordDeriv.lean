import Q484.HeightFull.ChosenWordExpand

namespace Q484.HeightGrid
open Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
variable {R A : Type} [CommRing R] [Fintype A] {D d n : ℕ}

private def rank61WordAdd (W : Fin d → A → MvPolynomial A R) (u : Fin n → Fin d) :
    MvPolynomial A R →+ MvPolynomial A R where
  toFun p := wordDeriv (fun i p => ∑ j, W i j * pderiv j p) u p
  map_zero' := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [wordDeriv]
      simp only [map_zero, mul_zero, Finset.sum_const_zero]
      exact ih (Fin.tail u)
  map_add' p q := by
    induction n generalizing p q with
    | zero => rfl
    | succ n ih =>
      simp only [wordDeriv, map_add, mul_add, Finset.sum_add_distrib]
      exact ih _ _ _

theorem rank61SingleWordDeriv (W : Fin D → A → MvPolynomial A R) (π : Fin D → Fin d)
    (u : Fin n → Fin d) (Q : MvPolynomial A R) :
    wordDeriv (fun i p => ∑ j, (∑ l, if π l = i then W l j else 0) * pderiv j p) u Q =
      ∑ w : Fin n → Fin D with π ∘ w = u, wordDeriv (fun i p => ∑ j, W i j * pderiv j p) w Q := by
  induction n generalizing Q with
  | zero =>
    rw [Finset.sum_filter, Fintype.sum_unique]
    rw [if_pos (Subsingleton.elim _ _)]
    rfl
  | succ n ih =>
    let V := fun i j => ∑ l, if π l = i then W l j else 0
    let T := fun l => ∑ j, W l j * pderiv j Q
    have h : (∑ j, (∑ l, if π l = u 0 then W l j else 0) * pderiv j Q) =
        ∑ l with π l = u 0, T l := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : π l = u 0 <;> simp [hl, T]
    rw [wordDeriv, h]
    let f := rank61WordAdd V (Fin.tail u)
    change f _ = _
    rw [map_sum]
    conv_rhs =>
      rw [Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (n+1) => Fin D)).sum_comp,
        Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hf : f (T l) = _ := ih (Fin.tail u) (T l)
    rw [hf, Finset.sum_filter]
    have hc (w : Fin n → Fin D) :
        π ∘ (Fin.cons l w : Fin (n+1) → Fin D) = u ↔ π l = u 0 ∧ π ∘ w = Fin.tail u := by
      constructor
      · intro he
        exact ⟨by simpa using congrFun he 0, by
          funext k
          simpa [Fin.tail] using congrFun he k.succ⟩
      · rintro ⟨hl, hw⟩
        funext k
        cases k using Fin.cases with
        | zero => simpa using hl
        | succ k => simpa [Fin.tail] using congrFun hw k
    by_cases hl : π l = u 0
    · rw [if_pos hl]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [Fin.consEquiv, hc, hl, wordDeriv, T, Fin.tail]
    · simp [Fin.consEquiv, hc, hl]

#print axioms rank61SingleWordDeriv
end
end Q484.HeightGrid
