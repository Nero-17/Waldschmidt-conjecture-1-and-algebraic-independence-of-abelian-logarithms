import Q484.Crystal.ExceptionNeroMatching
import Q484.Crystal.ExceptionNeroBudget
import Q484.Crystal.ExceptionNeroPhysicalMatrix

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
    {n d t M m : ℕ} (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d)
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

/-- The parameter can include the index of a pure power as well as the
matrix. Only the symmetric slots must have the same row at each parameter. -/
theorem exceptionNeroBackwardRows {T s : Finset I} {w : Ω → K}
    (F : I → Prop) [DecidablePred F] (a b : Ω → I → K)
    (same : ∀ x i k, F i → F k → a x i = a x k ∧ b x i = b x k)
    (p : NeroMatching (fun i k x => a x i * b x k - b x i * a x k) T s w)
    (hw : w ≠ 0)
    {n d t M m : ℕ} (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d)
    (hM : M = n-d) (hm : m ≤ M) (et : Even t) (em : Even m)
    (total : T.card = t+m) (sym : (T.filter F).card = t) :
    ∃ h j : ℕ, s.card + 2*h = t+m ∧ (s.filter F).card + j = t ∧
      j ≤ min t h ∧ 2*h-j ≤ m ∧
      let J := min t ((t+M-s.card)/2)
      j ≤ J ∧ J ≤ t ∧ s.card ≤ n ∧ Even s.card ∧ Even (n-s.card) ∧
      4*(t-J) ≤ s.card ∧ Even (s.card-4*(t-J)) ∧
      3*(t-J)+(s.card-4*(t-J)) = s.card+J-t ∧
      3*(t-J)+J+(s.card-4*(t-J)) ≤ M := by
  refine exceptionNeroBackward F ?_ p hw hn hb ht hM hm et em total sym
  intro i k fi fk
  funext x
  obtain ⟨ha,hb'⟩ := same x i k fi fk
  change a x i * b x k - b x i * a x k = 0
  rw [ha,hb',mul_comm,sub_self]

/-- Use a single linear readout for the entire matching expansion, so that
a linear combination of pure powers is never split into separate goals. -/
theorem exceptionNeroBackwardRead [CharZero K] {V : Type} [AddCommGroup V] [Module K V]
    (F : I → Prop) [DecidablePred F] (a b : Ω → I → K)
    (same : ∀ x i k, F i → F k → a x i = a x k ∧ b x i = b x k)
    (g : Ω → Matrix (Fin 2) (Fin 2) K) (hg : ∀ x, (g x).det = 1)
    (T : Finset I) (sel : I → Bool) (L : (Ω → K) →ₗ[K] V) (S : Submodule K V)
    {n d t M m : ℕ} (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d)
    (hM : M = n-d) (hm : m ≤ M) (et : Even t) (em : Even m)
    (total : T.card = t+m) (sym : (T.filter F).card = t)
    (read : ∀ s w, NeroMatching (fun i k x => a x i * b x k - b x i * a x k) T s w →
      w ≠ 0 → ∀ h j : ℕ, s.card + 2*h = t+m → (s.filter F).card + j = t →
      j ≤ min t h → 2*h-j ≤ m →
      let J := min t ((t+M-s.card)/2)
      j ≤ J → 4*(t-J) ≤ s.card → Even (s.card-4*(t-J)) → Even (n-s.card) →
      3*(t-J)+J+(s.card-4*(t-J)) ≤ M →
      ∀ r, L (neroCoeff (fun i x => neroRowLeft (a x) (b x) i (g x))
        (fun i x => neroRowRight (a x) (b x) i (g x)) s r * w) ∈ S) :
    L (∏ i ∈ T, if sel i then (fun x => neroRowLeft (a x) (b x) i (g x))
        else (fun x => neroRowRight (a x) (b x) i (g x))) ∈ S := by
  refine exceptionNeroMatching (fun i x => neroRowLeft (a x) (b x) i (g x))
    (fun i x => neroRowRight (a x) (b x) i (g x))
    (fun i k x => a x i * b x k - b x i * a x k)
    (fun i k x => exceptionNeroPhysicalDet (a x) (b x) i k (g x) (hg x))
    (S.comap L) T sel ?_
  intro s w p r
  by_cases hw : w = 0
  · rw [hw,mul_zero]
    exact (S.comap L).zero_mem
  obtain ⟨h,j,e,c,hj,hp,lim,_,_,_,en,slots,ev,_,cost⟩ :=
    exceptionNeroBackwardRows F a b same p hw hn hb ht hM hm et em total sym
  exact read s w p hw h j e c hj hp lim slots ev en cost r

#print axioms exceptionNeroBackwardRows
#print axioms exceptionNeroBackwardRead

theorem exceptionNeroBackwardExpand (S : Submodule K (Ω → K))
    (x y z : Ω → K) (n : ℕ)
    (read : ∀ p q : ℕ, p + q = n → x^p * y^q * z ∈ S) :
    (x+y)^n * z ∈ S := by
  induction n generalizing z with
  | zero => simpa using read 0 0 rfl
  | succ n ih =>
    rw [pow_succ,mul_assoc,add_mul,mul_add]
    apply S.add_mem
    · apply ih
      intro p q eq
      have h := read (p+1) q (by omega)
      rw [pow_succ] at h
      convert h using 1 <;> ring
    · apply ih
      intro p q eq
      have h := read p (q+1) (by omega)
      rw [pow_succ] at h
      convert h using 1 <;> ring

/-- Expand exactly J-j of the surviving identical rows. The exponents
are independent of the pure-power parameter and the matrix argument. -/
theorem exceptionNeroBackwardScalar (S : Submodule K (Ω → K))
    (F : I → Prop) [DecidablePred F] (s : Finset I) (r : I → Ω → K)
    (A B u v w : Ω → K) {t j J : ℕ}
    (same : ∀ i, F i → r i = A*u+B*v) (cnt : (s.filter F).card+j=t)
    (lo : j ≤ J) (hi : J ≤ t)
    (read : ∀ p q : ℕ, p+q=J-j →
      (A*u)^p*(B*v)^q*(A*u+B*v)^(t-J)*(∏ i ∈ s.filter (fun i => ¬ F i), r i)*w ∈ S) :
    (∏ i ∈ s, r i)*w ∈ S := by
  have hf : (∏ i ∈ s.filter F, r i) = (A*u+B*v)^((J-j)+(t-J)) := by
    calc
      _ = ∏ _i ∈ s.filter F, (A*u+B*v) :=
        Finset.prod_congr rfl (fun i hi' => same i (Finset.mem_filter.mp hi').2)
      _ = _ := by rw [Finset.prod_const, show (s.filter F).card = (J-j)+(t-J) by omega]
  rw [← Finset.prod_filter_mul_prod_filter_not s F r,hf,pow_add]
  simp only [mul_assoc] at read ⊢
  apply exceptionNeroBackwardExpand
  intro p q eq
  simpa only [mul_assoc] using read p q eq

#print axioms exceptionNeroBackwardExpand
#print axioms exceptionNeroBackwardScalar
end Q484.Crystal
