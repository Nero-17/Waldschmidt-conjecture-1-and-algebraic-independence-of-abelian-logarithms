import JActualTower1752Conjugate
namespace Q484.Curve

def tower1752Trace (G : Type*) [AddCommGroup G] :
    tower1752TraceKernel G ≃+ (Fin 4 → G) where
  toFun x i := x.val i.succ
  invFun y := ⟨Fin.cons (-(∑ i, y i)) y, by
    change ∑ i : Fin 5, (Fin.cons (-(∑ i, y i)) y : Fin 5 → G) i = 0
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : ∑ i, x.val i = 0 := x.property
      rw [Fin.sum_univ_succ] at h
      change (Fin.cons (-(∑ j : Fin 4, x.val j.succ)) (fun j : Fin 4 => x.val j.succ) :
        Fin 5 → G) 0 = x.val 0
      rw [Fin.cons_zero]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · simp
  right_inv := by
    intro y
    funext i
    simp
  map_add' := by
    intro x y
    rfl

theorem tower1752Trace_action {G : Type*} [AddCommGroup G]
    (f : G →+ G) (x : tower1752TraceKernel G) :
    tower1752Trace G (tower1752Lift f x) = fun i => f (tower1752Trace G x i) := rfl

theorem tower1752Trace_separate {G : Type*} [AddCommGroup G]
    (x y : tower1752TraceKernel G)
    (h : ∀ i : Fin 4, x.val i.succ = y.val i.succ) : x = y :=
  (tower1752Trace G).injective (funext h)

#print axioms tower1752Trace
#print axioms tower1752Trace_action
#print axioms tower1752Trace_separate
end Q484.Curve
