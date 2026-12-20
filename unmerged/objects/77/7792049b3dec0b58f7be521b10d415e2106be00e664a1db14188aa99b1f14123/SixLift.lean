import Q484.Unnumbered.Expansion
namespace Q484.Unnumbered
open Q484.Tensor

variable {N : ℕ} [NeZero N] (c : Fin 3 × Fin 3 → ZMod N) (hne : c ≠ 0)
    (hs : ∀ i j : Fin 3, ∑ k : Fin 3 × Fin 3, c k * (symmetricEntry i j k.1 k.2 : ZMod N) = 0)
include hne hs

theorem six_lift_full :
    ∃ d : Matrix (Fin 3) (Fin 3) ℤ, d ≠ 0 ∧ (∀ i j, d i j = -d j i) ∧
    (∀ i j, |d i j| < (N : ℤ)) ∧ (∀ i j, (d i j : ZMod N) = c (i,j)) ∧
    ∃ a : Matrix (Fin 3) (Fin 3) ℕ, a ≠ a.transpose ∧ (∀ i j, a i j < N) ∧
      ∀ i j, (a i j : ℤ) - a j i = d i j := by
  have diag (i : Fin 3) : c (i,i) = 0 := by
    have e := hs i i
    rw [Finset.sum_eq_single (i,i)] at e
    · simpa [symmetricEntry] using e
    · rintro ⟨a,b⟩ _ hab
      simp [symmetricEntry, show ¬(a = i ∧ b = i) from fun h => hab (Prod.ext h.1 h.2)]
    · simp
  have off (i j : Fin 3) (h : i ≠ j) : -c (j,i) = c (i,j) := by
    have he (k : Fin 3 × Fin 3) : c k * (symmetricEntry i j k.1 k.2 : ZMod N) =
        (if k = (i,j) then c k else 0) + (if k = (j,i) then c k else 0) := by
      by_cases h1 : k = (i,j)
      · subst k; simp [symmetricEntry,h]
      by_cases h2 : k = (j,i)
      · subst k; simp [symmetricEntry,h.symm]
      simp [symmetricEntry,h1,h2,show ¬(k.1 = i ∧ k.2 = j) from fun e => h1 (Prod.ext e.1 e.2),show ¬(k.1 = j ∧ k.2 = i) from fun e => h2 (Prod.ext e.1 e.2)]
    have e := hs i j
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    exact (eq_neg_of_add_eq_zero_left e).symm
  let d : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j =>
    if i < j then ((c (i,j)).val : ℤ) else if j < i then -((c (j,i)).val : ℤ) else 0
  have hd (i j) : d i j = -d j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [d,h,not_lt.mpr h.le]
    · subst j; simp [d]
    · simp [d,h,not_lt.mpr h.le]
  have hb (i j) : |d i j| < (N : ℤ) := by
    have h1 := (c (i,j)).val_lt
    have h2 := (c (j,i)).val_lt
    simp only [d,Matrix.of_apply]
    split_ifs <;> rw [abs_eq_max_neg] <;> omega
  have hc (i j) : (d i j : ZMod N) = c (i,j) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [d,h]
    · subst j; simp [d,diag]
    · simp [d,h,not_lt.mpr h.le,off i j h.ne']
  have hn : d ≠ 0 := by
    intro e
    apply hne
    funext ⟨i,j⟩
    simpa [e] using (hc i j).symm
  obtain ⟨a,ha,he⟩ := separation_skew_lift N d hd hb
  refine ⟨d,hn,hd,hb,hc,a,?_,ha,he⟩
  intro e
  apply hn
  ext i j
  have hij : a i j = a j i := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℕ => M i j) e
  rw [← he,hij,sub_self]; rfl

theorem six_lift :
    ∃ a : Matrix (Fin 3) (Fin 3) ℕ, (∀ i j, a i j < N) ∧
      ∀ i j, (a i j : ZMod N) - a j i = c (i,j) := by
  obtain ⟨d,_,_,_,hc,a,_,ha,he⟩ := six_lift_full c hne hs
  refine ⟨a,ha,fun i j => ?_⟩
  simpa [← he] using hc i j

end Q484.Unnumbered


