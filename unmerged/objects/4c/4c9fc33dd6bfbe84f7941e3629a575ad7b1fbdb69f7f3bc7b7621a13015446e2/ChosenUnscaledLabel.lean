import Q484.HeightFull.LabelSplit
namespace Q484.Height
open Q484.Crystal
variable {I : Type} [LinearOrder I] {p : ℕ} [Fact p.Prime]
theorem chosenUnscaledLabel (n : ZMod p) (hn : n ≠ 0)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p)
    (x : Col I (PairIndex I) → ZMod p) :
    columnSplit I p (markFieldAct (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
      (1/n) 1 u c x) =
      (mOneAct 1 n (fun i => ((u i).1/n,(u i).2/n)) c (columnSplit I p x).1,
        (columnSplit I p x).2) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    apply Prod.ext <;> simp [columnSplit,mOneAct,markShift,markFieldAct] <;> field_simp <;> ring
  · funext a
    simp [columnSplit,mOneAct,markCentral,markDet,markFieldAct]
    field_simp
    <;> ring
#print axioms chosenUnscaledLabel
end Q484.Height
