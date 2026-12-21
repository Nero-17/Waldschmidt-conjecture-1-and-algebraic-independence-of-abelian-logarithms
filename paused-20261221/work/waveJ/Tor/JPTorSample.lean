import JPTorRow

namespace Q484.Local
variable {n k draws : ℕ} {Row Grid : Type}

noncomputable def fwSingleFactor (i : Fin (n+1)) (Grid : Type) :
    (Fin (n+1) → Grid) ≃ Grid × (Fin n → Grid) := by
  let e : Fin 1 ↪ Fin (n+1) := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let one : (Fin 1 → Grid) ≃ Grid :=
    { toFun := fun u => u 0
      invFun := fun t _ => t
      left_inv := fun u => funext fun j => congrArg u (Subsingleton.elim 0 j)
      right_inv := fun _ => rfl }
  exact (shiftSplitFixed e Grid).trans (Equiv.prodCongr one (Equiv.refl _))

noncomputable def fwMarkedSample (v : Row ≃ (Fin (n+1) → Grid))
    (e : Fin k ↪ Fin draws) (i : Fin (n+1)) :
    (Fin draws → Row) ≃ ((Fin k → Grid) ×
      ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row))) := by
  let a := v.trans (fwSingleFactor i Grid)
  exact (shiftSplitFixed e Row).trans
    { toFun := fun x => (fun j => (a (x.1 j)).1, (fun j => (a (x.1 j)).2, x.2))
      invFun := fun y => (fun j => a.symm (y.1 j, y.2.1 j), y.2.2)
      left_inv := by
        intro x
        apply Prod.ext
        · funext j
          exact a.symm_apply_apply (x.1 j)
        · rfl
      right_inv := by
        intro y
        apply Prod.ext
        · funext j
          exact congrArg Prod.fst (a.apply_symm_apply (y.1 j, y.2.1 j))
        · apply Prod.ext
          · funext j
            exact congrArg Prod.snd (a.apply_symm_apply (y.1 j, y.2.1 j))
          · rfl }

@[simp] theorem fwMarkedSample_fst (v : Row ≃ (Fin (n+1) → Grid))
    (e : Fin k ↪ Fin draws) (i : Fin (n+1)) (x : Fin draws → Row) (j : Fin k) :
    (fwMarkedSample v e i x).1 j = v (x (e j)) i := rfl

variable {V G : Type} [AddCommGroup V] [AddCommGroup G]
    (F : Type*) [Field F] [CharZero F] (p : V →+ G)
    (onto : Function.Surjective p) [Module F p.ker]
    (N : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)
    (e : Fin k ↪ Fin draws)
    (x : Fin draws → {z : V // N • z = y} × (Fin n → {t : V // N • t = 0}))
    (j : Fin k)

theorem fwMarkedSample_zero :
    ((fwMarkedSample (fwVectorRow F p onto n N hn y b hb) e 0 x).1 j).val =
      p (x (e j)).1.val - p b :=
  fwVectorRow_zero F p onto n N hn y b hb (x (e j))

theorem fwMarkedSample_succ (i : Fin n) :
    ((fwMarkedSample (fwVectorRow F p onto n N hn y b hb) e i.succ x).1 j).val =
      p ((x (e j)).2 i).val :=
  fwVectorRow_succ F p onto n N hn y b hb (x (e j)) i

end Q484.Local
