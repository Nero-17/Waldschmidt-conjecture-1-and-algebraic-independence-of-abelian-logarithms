import Q484.Katz.Entry77GridShiftValues
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.FourierCut
noncomputable section
variable {d N : ℕ} [NeZero N] (h : Fin d ≃ Letter Unit)
def entry77GridPairValue (A : Frame ℂ) (r : Fin 2) (a : Fin 2 → ZMod N) :=
  ∑ l : Fin 2, ((2 * Real.pi * Complex.I) * A⁻¹ r l) * ((a l).val / (N:ℂ))
theorem entry77GridShiftColumn (U : Frame ℂ) (V : Unit → Frame ℂ)
    (x : Multiplicative (Fin (d+1) → ZMod N)) (i : Entry77Axes) :
    let f := periodForms (manyPairIndex h) (manyPairPeriod h U V) (fun _ => false)
    let a := entry77GridColumn h x.toAdd i
    f.z i (entry77GridArg x) = entry77GridPairValue (i.1.elim U V) 0 a ∧
    f.t i (entry77GridArg x) = entry77GridPairValue (i.1.elim U V) 1 a := by
  intro f a
  have eq (r : Fin 2) : manyPairRow h U V i r (entry77GridArg x ∘ Fin.succ) =
      entry77GridPairValue (i.1.elim U V) r a := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,
      Function.comp_apply,manyPairIndex_log,Complex.ofReal_div,Complex.ofReal_natCast,a,manyPairRow,entry77GridPairValue,entry77GridColumn,entry77GridArg,
      Q484.FourierCut.gridPoint,residuePoint]
  have hf := entry77FullForms h U V (entry77GridArg x)
  exact ⟨(hf.2.1 i).trans (eq 0),(hf.2.2.1 i).trans (eq 1)⟩
#print axioms entry77GridShiftColumn
end
end Q484.Katz
