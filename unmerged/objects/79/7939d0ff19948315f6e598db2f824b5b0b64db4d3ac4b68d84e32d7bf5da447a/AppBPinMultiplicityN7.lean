import Q484.Unnumbered.AppBPinsActualN7
namespace Q484.Unnumbered.PinsActualN7
open scoped Classical
noncomputable section
variable (D : PinsActualN7) {n d : ℕ}
  (rows : ∀ v, ControllerRows n (D.Legal v))
def pinMultiplicityN7 (v : D.V) (b : Fin (rows v).slots → Bool) : ℕ :=
  (Finset.univ.filter (fun q : D.Legal v => (rows v).tape q = b)).card
theorem pinFiberSumN7 (v : D.V)
    (main : (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ) :
    (∑ q : D.Legal v, main ((rows v).tape q)) =
      ∑ b : Fin (rows v).slots → Bool, D.pinMultiplicityN7 rows v b • main b := by
  calc
    _ = ∑ q : D.Legal v, ∑ b : Fin (rows v).slots → Bool,
          if (rows v).tape q = b then main b else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [← Finset.sum_filter, Finset.sum_const]
      rfl
variable (network : ∀ v : D.V, (Fin (rows v).slots → Bool) →
  (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ)
theorem pinMultiplicityRawN7 :
    (D.pairs rows network).rawPairSumN7 =
      ∑ v : D.V, (2 : ℝ) ^ D.weight v •
        ∑ b : Fin (rows v).slots → Bool,
          D.pinMultiplicityN7 rows v b • network v b b := by
  rw [(D.pairs rows network).rawPairSum_eqN7, (D.pairs rows network).terms]
  change (∑ v : D.V, ∑ q : D.Legal v, (2 : ℝ) ^ D.weight v •
      network v ((rows v).tape q) ((rows v).tape q)) = _
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [← Finset.smul_sum]
  exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ =>
    (2 : ℝ) ^ D.weight v • M) (D.pinFiberSumN7 rows v (fun b => network v b b))
end
#print axioms pinMultiplicityRawN7
end Q484.Unnumbered.PinsActualN7
