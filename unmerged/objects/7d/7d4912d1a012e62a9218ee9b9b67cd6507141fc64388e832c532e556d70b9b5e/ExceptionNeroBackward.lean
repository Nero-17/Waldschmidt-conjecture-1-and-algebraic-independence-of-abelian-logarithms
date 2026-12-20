import Q484.Crystal.ExceptionNeroMatching
import Q484.Crystal.ExceptionNeroBudget

namespace Q484.Crystal
variable {I Ω K : Type} [Field K] [DecidableEq I]

theorem exceptionNeroBackwardFF {V : Type} (f : V → V → Ω → K)
    (symm : ∀ x y, f x y = f y x) (x y : V) :
    f x y - f y x = 0 := sub_eq_zero.mpr (symm x y)

/-- Count mixed edges by the drop in the number of free symmetric slots.
A nonzero weight rules out edges between two such slots. -/
theorem exceptionNeroBackwardCount {δ : I → I → Ω → K} {T s : Finset I}
    {w : Ω → K} (F : I → Prop) [DecidablePred F]
    (ff : ∀ i k, F i → F k → δ i k = 0)
    (p : NeroMatching δ T s w) (hw : w ≠ 0) :
    ∃ h j : ℕ, s.card + 2*h = T.card ∧
      (s.filter F).card + j = (T.filter F).card ∧ j ≤ h := by
  induction p with
  | start => exact ⟨0, 0, by simp⟩
  | @pair s w i k hi hk ne prev ih =>
    obtain ⟨h,j,e,c,le⟩ := ih (right_ne_zero_of_mul hw)
    rw [Finset.card_insert_of_notMem (by simp [ne,hi]), Finset.card_insert_of_notMem hk] at e
    by_cases fi : F i
    · have nk : ¬ F k := fun fk => (left_ne_zero_of_mul hw) (ff i k fi fk)
      simp [Finset.filter_insert,fi,nk,hi] at c
      exact ⟨h+1,j+1,by omega,by omega,by omega⟩
    · by_cases fk : F k
      · simp [Finset.filter_insert,fi,fk,hk] at c
        exact ⟨h+1,j+1,by omega,by omega,by omega⟩
      · simp [Finset.filter_insert,fi,fk] at c
        exact ⟨h+1,j,by omega,c,by omega⟩

theorem exceptionNeroBackward {δ : I → I → Ω → K} {T s : Finset I}
    {w : Ω → K} (F : I → Prop) [DecidablePred F]
    (ff : ∀ i k, F i → F k → δ i k = 0)
    (p : NeroMatching δ T s w) (hw : w ≠ 0)
    {n d t M m : ℕ} (hn : 4 ∣ n) (hb : 6*d+8 ≤ n) (ht : t ≤ d)
    (hM : M = n-d) (hm : m ≤ M) (et : Even t) (em : Even m)
    (total : T.card = t+m) (sym : (T.filter F).card = t) :
    ∃ h j : ℕ, s.card + 2*h = t+m ∧ (s.filter F).card + j = t ∧
      j ≤ min t h ∧ 2*h-j ≤ m ∧
      let J := min t ((t+M-s.card)/2)
      j ≤ J ∧ J ≤ t ∧ s.card ≤ n ∧ Even s.card ∧ Even (n-s.card) ∧
      4*(t-J) ≤ s.card ∧ Even (s.card-4*(t-J)) ∧
      3*(t-J)+(s.card-4*(t-J)) = s.card+J-t ∧
      3*(t-J)+J+(s.card-4*(t-J)) ≤ M := by
  obtain ⟨h,j,e,c,le⟩ := exceptionNeroBackwardCount F ff p hw
  rw [total] at e
  rw [sym] at c
  have sub := Finset.card_le_card (Finset.filter_subset F s)
  have hj : j ≤ min t h := le_min (by omega) le
  have hp : 2*h-j ≤ m := by omega
  exact ⟨h,j,e,c,hj,hp,exceptionNeroBudget hn hb ht hM hm e hj hp et em⟩

#print axioms exceptionNeroBackwardFF
#print axioms exceptionNeroBackwardCount
#print axioms exceptionNeroBackward
end Q484.Crystal
