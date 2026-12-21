import JMTorKernelSplit
import JLShiftSplit
namespace Q484.Local
variable {k draws : ℕ} {H G : Type} [Group H] [Group G]
noncomputable def fwSampleSplit (e : Fin k ↪ Fin draws) (f : H →* G)
    (hf : Function.Surjective f) :
    (Fin draws → H) ≃ ((Fin k → G) × ((Fin k → f.ker) × (Fin (draws - k) → H))) :=
  (shiftSplitFixed e H).trans
    { toFun := fun p => (fun i => (fwKernelSplit f hf (p.1 i)).1,
        (fun i => (fwKernelSplit f hf (p.1 i)).2, p.2))
      invFun := fun q => (fun i => (fwKernelSplit f hf).symm (q.1 i, q.2.1 i), q.2.2)
      left_inv := by
        intro p
        apply Prod.ext
        · funext i
          exact (fwKernelSplit f hf).symm_apply_apply (p.1 i)
        · rfl
      right_inv := by
        intro q
        apply Prod.ext
        · funext i
          exact congrArg Prod.fst ((fwKernelSplit f hf).apply_symm_apply (q.1 i, q.2.1 i))
        · apply Prod.ext
          · funext i
            exact congrArg Prod.snd ((fwKernelSplit f hf).apply_symm_apply (q.1 i, q.2.1 i))
          · rfl }
@[simp] theorem fwSampleSplit_fst (e : Fin k ↪ Fin draws) (f : H →* G)
    (hf : Function.Surjective f) (x : Fin draws → H) (i : Fin k) :
    (fwSampleSplit e f hf x).1 i = f (x (e i)) := rfl
end Q484.Local
