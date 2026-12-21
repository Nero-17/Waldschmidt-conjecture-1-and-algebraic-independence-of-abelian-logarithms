import JLNSevenOutputs

open Filter Topology
namespace Q484.AddGauss

theorem n7_log_limits_do_not_normalize
    (L : Type) [NontriviallyNormedField L] [CharZero L] :
    ∃ (l : OpenPartialHomeomorph L L) (a : ℕ → L → L) (e : L → L),
      0 ∈ l.source ∧ (∀ n, a n 0 = 0) ∧
      (∀ᶠ x in 𝓝 (0 : L), Tendsto (fun n => a n x) atTop (𝓝 (l x))) ∧
      (∀ᶠ z in 𝓝 (0 : L × L), Tendsto
        (fun n => a n (z.1 + z.2) - (a n z.1 + a n z.2)) atTop (𝓝 0)) ∧
      (∀ᶠ x in 𝓝 (0 : L), e x ∈ l.source ∧ l (e x) = x) ∧
      AnalyticAt L e 0 ∧ ¬ HasFDerivAt e (ContinuousLinearMap.id L L) 0 := by
  let h : L ≃ₜ L :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_id.neg
      continuous_invFun := continuous_id.neg }
  refine ⟨h.toOpenPartialHomeomorph, fun _ x => -x, fun x => -x,
    Set.mem_univ _, fun _ => neg_zero, ?_, ?_, ?_, ?_, ?_⟩
  · exact Eventually.of_forall fun x => tendsto_const_nhds
  · refine Eventually.of_forall fun z => ?_
    simp only [neg_add, sub_self]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun x => ⟨Set.mem_univ _, neg_neg x⟩
  · exact (analyticAt_id : AnalyticAt L (id : L → L) 0).neg
  · intro hd
    have hu := ((hasFDerivAt_id (𝕜 := L) (0 : L)).neg).unique hd
    have he : -(1 : L) = 1 := congrArg (fun f : L →L[L] L => f 1) hu
    have htwo : (2 : L) = 0 := by
      calc
        (2 : L) = 1 + 1 := two_eq_one_add_one
        _ = -1 + 1 := congrArg (fun x : L => x + 1) he.symm
        _ = 0 := neg_add_cancel _
    exact two_ne_zero htwo

end Q484.AddGauss
