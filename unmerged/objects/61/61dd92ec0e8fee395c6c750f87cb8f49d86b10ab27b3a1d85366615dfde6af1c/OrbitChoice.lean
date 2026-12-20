import Q484.Height.MarkedChoice
import Q484.Main.SelectedSequence

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter

theorem orbit_choice {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) :
    ∃ j : ℕ → ℕ, Tendsto (fun t => stageSize d (level b d t) (j t)) atTop atTop ∧
      ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t) ∧
        Metric.infDist (pureCoordinates (2*r) w)
          (markedStage r w (cutoff b t) (stageError d (level b d t)) (j t) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d t) (j t))^5))⁻¹ := by
  have hex : ∀ᶠ t in atTop, ∃ j, markStopped r d w (cutoff b t) (level b d t) j ∧
      Metric.infDist (pureCoordinates (2*r) w)
        (markedStage r w (cutoff b t) (stageError d (level b d t)) j : Set _) ≤
        ((2:ℝ)^((stageSize d (level b d t) j)^5))⁻¹ := by
    filter_upwards [(level_top b d).eventually (eventual_pure_stage (2*r) w .scalar hw d hd),
      eventually_ge_atTop 1] with t hs ht
    obtain ⟨j,hj,hc,hq,hclose,_,hstop⟩ :=
      hs (cutoff b t) (fun _ hi => cutoff_le hb ht hi.le)
    exact ⟨j,⟨hj,hc,hq,hstop⟩,hclose⟩
  obtain ⟨j,hj⟩ := choose_nat_eventually hex
  refine ⟨j,tendsto_atTop.2 ?_,hj⟩
  intro N
  filter_upwards [(level_top b d).eventually (eventually_ge_atTop N),
    (level_top b d).eventually (eventually_ge_atTop 1)] with t hN ht
  exact hN.trans (stageSize_ge d (level b d t) (j t) ht)

end Q484.Height
