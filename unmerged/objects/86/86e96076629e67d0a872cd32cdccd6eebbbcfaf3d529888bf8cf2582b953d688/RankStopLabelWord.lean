import Q484.HeightFull.LabelWord

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
variable {I G : Type} [Group G] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N p : ℕ} [Fact p.Prime]

theorem rankStopLabelWord (h : p ∣ N) (σ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (e m : ZMod p) (hm : m ≠ 0)
    (act : ∀ (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p), ∃ g : G,
      ∀ v Y, columnSplit I p (reduceRepresentation h σ g ((columnSplit I p).symm (v,Y))) =
        (mOneAct e m u c v,Y))
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p) :
    ∃ g : G, ∀ k x, reduceRepresentation h (wordRepresentation k σ) g x =
      (Matrix.of fun i j : MarkWord I (PairIndex I) k => ∏ s,
        markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2) (e/m) 1 u c
          (i s) (j s)).mulVec x := by
  refine label_word_image h σ (e/m) 1 ?_ u c
  intro w b
  obtain ⟨g,hg⟩ := act (m⁻¹ • w) b
  refine ⟨g, fun v Y => ?_⟩
  rw [hg]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl
  · funext i
    apply Prod.ext <;> simp only [mOneAct, markShift, Pi.smul_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul] <;> field_simp
  · funext j
    simp only [mOneAct, markCentral, markDet, Pi.smul_apply, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, div_eq_mul_inv]
    ring

#print axioms rankStopLabelWord
end Q484.Height
