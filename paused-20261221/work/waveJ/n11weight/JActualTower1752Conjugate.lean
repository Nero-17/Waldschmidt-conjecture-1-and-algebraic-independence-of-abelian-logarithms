import JActualTower1631WeilTrace
namespace Q484.Curve

def tower1752TraceKernel (G : Type*) [AddCommGroup G] : AddSubgroup (Fin 5 → G) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    change ∑ i, (x + y) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change ∑ i, x i = 0 at hx
    change ∑ i, (-x) i = 0
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, hx, neg_zero]

def tower1752Lift {G : Type*} [AddCommGroup G] (f : G →+ G) :
    tower1752TraceKernel G →+ tower1752TraceKernel G where
  toFun x := ⟨fun i => f (x.val i), by
    change ∑ i, f (x.val i) = 0
    rw [← map_sum, show ∑ i, x.val i = 0 from x.property, map_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    exact map_zero f
  map_add' := by
    intro x y
    apply Subtype.ext
    funext i
    exact map_add f (x.val i) (y.val i)

theorem tower1752Conjugate {G : Type*} [AddCommGroup G]
    (cm conjugate : G →+ G) (square : ∀ x, cm (cm x) = -x)
    (anti : ∀ x, conjugate (cm x) = -cm (conjugate x))
    (T : tower1752TraceKernel G)
    (fixed : tower1752Lift conjugate T = T)
    (infiniteOrder : ∀ n : ℕ, 0 < n → n • T ≠ 0) :
    ∀ n : ℕ, 0 < n →
      tower1752Lift conjugate (n • tower1752Lift cm T) ≠ n • tower1752Lift cm T := by
  have hanti : tower1752Lift conjugate (tower1752Lift cm T) =
      -tower1752Lift cm T := by
    calc
      _ = -tower1752Lift cm (tower1752Lift conjugate T) := by
        apply Subtype.ext
        funext i
        exact anti (T.val i)
      _ = _ := by rw [fixed]
  have hsq : tower1752Lift cm (tower1752Lift cm T) = -T := by
    apply Subtype.ext
    funext i
    exact square (T.val i)
  intro n hn he
  rw [map_nsmul, hanti, smul_neg] at he
  have hz : (2 * n) • tower1752Lift cm T = 0 := by
    rw [mul_smul, two_smul]
    exact (congrArg (fun u => u + n • tower1752Lift cm T) he).symm.trans (neg_add_cancel _)
  have h := congrArg (tower1752Lift cm) hz
  rw [map_nsmul, hsq, smul_neg, map_zero, neg_eq_zero] at h
  exact infiniteOrder (2*n) (by omega) h

#print axioms tower1752Conjugate
end Q484.Curve
