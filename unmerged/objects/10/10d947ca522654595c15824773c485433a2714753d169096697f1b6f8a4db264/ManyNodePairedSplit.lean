import Q484.JointCrystal.ManyNodePureError
import Q484.JointCrystal.ManyNodePairedActive
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Smooth Q484.Arch Q484.Upper Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {I J : Type} [DecidableEq I] {d N : ℕ} [NeZero N] (h : Fin d ≃ Col I J)

def manyNodeGridSource (a : Option I) : (Fin d → ZMod N) → FullGrid (Fin 2) N :=
  a.elim (curvePureSource h ()) (curveMarkedSource h)

theorem manyNodeGridSplit (a : Option I) :
    ∃ (W : Type) (_ : Fintype W) (f : (Fin d → ZMod N) ≃ W × FullGrid (Fin 2) N),
      ∀ y, (f y).2 = manyNodeGridSource h a y := by
  cases a with
  | none => exact ⟨curvePureFiber h N,inferInstance,curvePureSplit h,fun _ => rfl⟩
  | some i => exact ⟨curveMarkFiber h i N,inferInstance,curveMarkSplit h i,fun _ => rfl⟩

theorem manyNodePairedSplit {M S T : Type} [LinearOrder M]
    (e : Fin d ≃ Col M (PairIndex M)) (mark : S → Option M) (w : S ⊕ T) :
    ∃ (W : Type) (_ : Fintype W) (f : (Fin d → ZMod N) ≃ W × FullGrid (Fin 2) N),
      ∀ y, (f y).2 = Sum.elim (fun s => manyNodeGridSource e (mark s))
        (fun _ : T => curvePureSource (e.trans manyNodeSwap) ()) w y := by
  cases w with
  | inl s => exact manyNodeGridSplit e (mark s)
  | inr t => exact manyNodeGridSplit (e.trans manyNodeSwap) none

#print axioms manyNodePairedSplit
end
end Q484.JointCrystal
