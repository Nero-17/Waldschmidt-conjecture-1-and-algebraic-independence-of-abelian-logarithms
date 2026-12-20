import Mathlib
namespace Q484.JointCrystal

theorem pairFiberDistinctN7 {d N : ℕ} (H : Fin d → ℂ) (I : Set (Fin d → Fin N))
    (ann : (Fin d → ZMod N) → Prop)
    (same : ∀ i ∈ I, ∀ j ∈ I, ann (fun p => ((i p).val : ZMod N) - (j p).val))
    (separate : ∀ v : Fin d → ℤ, v ≠ 0 → (∀ p, |v p| < N) →
      ann (fun p => (v p : ZMod N)) → ∑ p, (v p : ℂ) * H p ≠ 0) :
    Set.InjOn (fun i : Fin d → Fin N => ∑ p, ((i p).val : ℂ) * H p) I := by
  intro i hi j hj eq
  by_contra ne
  let v := fun p => ((i p).val : ℤ) - (j p).val
  have nz : v ≠ 0 := by
    intro h
    apply ne
    funext p
    have he := congrFun h p
    simp [v] at he
    omega
  have hb (p : Fin d) : |v p| < N := by
    unfold v
    rw [abs_lt]
    constructor <;> omega
  have ha : ann (fun p => (v p : ZMod N)) := by
    simpa [v] using same i hi j hj
  apply separate v nz hb ha
  simp only [v,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr eq
#print axioms pairFiberDistinctN7
end Q484.JointCrystal
