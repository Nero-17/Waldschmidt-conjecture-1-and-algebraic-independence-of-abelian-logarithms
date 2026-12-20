import Q484.Unnumbered.ControllerDecodeN6

namespace Q484.Unnumbered.ControllerRows
open scoped Classical
noncomputable section

variable {bits : ℕ} {Pair : Type} (c : ControllerRows bits Pair) (u : Fin bits → Bool)

/-- The last state is stored, including when the time cap is zero. -/
structure FiniteRowsN7 where
  pair : Pair
  copy : Fin bits → Bool
  row : Fin (c.cap + 1) → c.State
  left : Fin c.slots → Bool
  right : Fin c.slots → Bool
  read : ∀ k, copy k = u k
  start : row 0 = c.init copy pair
  next : ∀ k : Fin c.cap, row k.succ = c.step pair k.val (row k.castSucc)
  pin : ∀ k, left k = c.tape pair k
  agree : ∀ k, right k = left k

def finiteRunN7 (q : Pair) : c.FiniteRowsN7 u where
  pair := q
  copy := u
  row := fun k => c.run u q k.val
  left := c.tape q
  right := c.tape q
  read := fun _ => rfl
  start := rfl
  next := by
    intro k
    change c.run u q (k.val + 1) = c.step q k.val (c.run u q k.val)
    rw [run, if_pos k.isLt]
  pin := fun _ => rfl
  agree := fun _ => rfl

def finiteDecodeN7 : c.FiniteRowsN7 u ≃ Pair where
  toFun t := t.pair
  invFun := c.finiteRunN7 u
  right_inv _ := rfl
  left_inv := by
    rintro ⟨q,w,r,x,y,hw,h0,hs,hx,hy⟩
    have hw' := funext hw
    have hy' := funext hy
    have hx' := funext hx
    subst w
    subst y
    subst x
    have eq : r = fun k => c.run u q k.val := by
      funext k
      refine Fin.induction ?_ ?_ k
      · exact h0
      · intro j ih
        change r j.succ = c.run u q (j.val + 1)
        rw [hs j, ih, run, if_pos j.isLt, Fin.coe_castSucc]
    subst r
    rfl

def finiteTraceN7 : c.FiniteRowsN7 u ≃ c.Trace u :=
  (c.finiteDecodeN7 u).trans (c.decode u).symm

theorem finiteTraceN7_row (t : c.FiniteRowsN7 u) (n : ℕ) :
    (c.finiteTraceN7 u t).row n = t.row ⟨min n c.cap, by omega⟩ := by
  obtain ⟨q,rfl⟩ := (c.finiteDecodeN7 u).symm.surjective t
  change c.run u q n = c.run u q (min n c.cap)
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < c.cap
    · rw [min_eq_left (by omega : n+1 ≤ c.cap)]
    · rw [run, if_neg hn, ih, min_eq_right (by omega : c.cap ≤ n),
        min_eq_right (by omega : c.cap ≤ n+1)]

instance [Fintype Pair] : Fintype (c.FiniteRowsN7 u) :=
  Fintype.ofEquiv Pair (c.finiteDecodeN7 u).symm

theorem finiteTraceN7_sum [Fintype Pair] {M : Type} [AddCommMonoid M]
    (f : c.Trace u → M) :
    (∑ t : c.FiniteRowsN7 u, f (c.finiteTraceN7 u t)) = ∑ t, f t :=
  Equiv.sum_comp (c.finiteTraceN7 u) f

#print axioms finiteTraceN7_row
#print axioms finiteTraceN7_sum
end
end Q484.Unnumbered.ControllerRows
