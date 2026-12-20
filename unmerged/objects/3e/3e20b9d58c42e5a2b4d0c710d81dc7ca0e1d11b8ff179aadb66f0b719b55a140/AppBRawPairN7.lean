import Q484.Unnumbered.AppBValidPairsN6

namespace Q484.Unnumbered.ValidPairsN6
open scoped Classical
noncomputable section

variable {n d : ℕ} {P : ControllerPlan n d} (D : ValidPairsN6 P)

/-- Read the accepted exterior messages before sorting by requested exponent.
Distinct descriptors remain distinct even when the pin strings agree. -/
def rawPairSumN7 : Matrix (Fin d) (Fin d) ℝ :=
  ∑ q : D.Selector × D.Descriptor, ∑ v : P.V,
    if D.accepted q.1 q.2 ∧ D.old q.1 + D.shift q.2 = D.requested v then
      (2 : ℝ) ^ D.weight v • D.main v (D.pins v q.1 q.2) else 0

theorem rawPairSum_eqN7 : D.rawPairSumN7 = D.exterior := by
  unfold rawPairSumN7 exterior
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro v _
  rw [Finset.smul_sum, ← Finset.sum_filter]
  exact Finset.sum_bij' (fun q h => ⟨q,(Finset.mem_filter.mp h).2⟩)
    (fun q _ => q.val) (fun _ _ => Finset.mem_univ _)
    (fun q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,q.property⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end
#print axioms rawPairSum_eqN7
end Q484.Unnumbered.ValidPairsN6
