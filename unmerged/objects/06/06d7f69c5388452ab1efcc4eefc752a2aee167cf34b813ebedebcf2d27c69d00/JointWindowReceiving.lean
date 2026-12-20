import Q484.CrystalFull.JointWindowGrid
namespace Q484.CrystalFull
open Q484.JointCrystal Q484.Crystal
open scoped Classical

/-- Place any given node at the origin of the interpolation subgrid, with
the same natural coordinates at every characteristic-zero receiving field. -/
theorem joint_receiving_subgrid {V : Type} {t d N : ℕ} (h : t*d < N) (y : V → Fin N) :
    ∃ e : V → Fin (t*d+1) → Fin N,
      (∀ i, e i 0 = y i) ∧
      (∀ (K : Type) [Field K] [CharZero K], ∀ i, Function.Injective
        (fun j : Fin (t*d+1) => ((e i j).val : K))) ∧
      Function.Injective (fun x : V → Fin (t*d+1) => fun i => e i (x i)) := by
  let f : Fin (t*d+1) → Fin N := fun j => ⟨j.val,j.isLt.trans_le h⟩
  let e (i : V) := (Equiv.swap (f 0) (y i)) ∘ f
  have inj (i : V) : Function.Injective (e i) := by
    intro x z he
    have heq : f x = f z := (Equiv.swap (f 0) (y i)).injective he
    have hval := congrArg (@Fin.val N) heq
    exact Fin.ext hval
  refine ⟨e,fun i => Equiv.swap_apply_left _ _,?_,?_⟩
  · intro K _ _ i j l he
    exact inj i (Fin.ext (Nat.cast_injective (R := K) he))
  · intro x z he
    exact funext fun i => inj i (congrFun he i)

end Q484.CrystalFull


