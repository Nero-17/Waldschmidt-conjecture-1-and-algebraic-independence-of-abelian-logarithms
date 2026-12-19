import Q484.HeightFull.ChosenStage
import Q484.Height.MarkedChoice
import Q484.Scales.Assembly
namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenStageStop (r d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) (b : ℕ) (hb : 0 < b) :
    ∃ j : ℕ → ℕ, Tendsto (fun l => stageSize d (level b d l) (j l)) atTop atTop ∧
      (∀ᶠ l in atTop, ∀ i < j l,
        cutoff b l i ≤ ((2^((stageSize d (level b d l) (j l))^4) : ℕ) : ℤ) ∧
        stageError d (level b d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b d l) (j l))^5))⁻¹) ∧
      ∀ᶠ l in atTop, markStopped r d w (cutoff b l) (level b d l) (j l) := by
  classical
  let P : ℕ → ℕ → Prop := fun l j => markStopped r d w (cutoff b l) (level b d l) j ∧
    ∀ i < j, cutoff b l i ≤ ((2^((stageSize d (level b d l) j)^4) : ℕ) : ℤ) ∧
      stageError d (level b d l) i ≤ ((2:ℝ)^(2*(stageSize d (level b d l) j)^5))⁻¹
  have hex : ∀ᶠ l in atTop, ∃ j, P l j := by
    filter_upwards [(level_top b d).eventually (eventual_pure_stage (2*r) w .scalar hw d hd),
      eventually_ge_atTop 1] with l h hl
    obtain ⟨j,hj,hc,hq,_,hprev,hstop⟩ := h (cutoff b l) (fun _ hi => cutoff_le hb hl hi.le)
    exact ⟨j,⟨hj,hc,hq,hstop⟩,hprev⟩
  let j : ℕ → ℕ := fun l => if h : ∃ i, P l i then Classical.choose h else 0
  have hp : ∀ᶠ l in atTop, P l (j l) := by
    filter_upwards [hex] with l h
    simpa only [j,dif_pos h] using Classical.choose_spec h
  refine ⟨j,tendsto_atTop.2 ?_,hp.mono (fun _ h => h.2),hp.mono (fun _ h => h.1)⟩
  intro N
  filter_upwards [(level_top b d).eventually (eventually_ge_atTop N),
    (level_top b d).eventually (eventually_ge_atTop 1)] with l hl hl1
  exact hl.trans (stageSize_ge d _ (j l) hl1)

#print axioms chosenStageStop
end Q484.Height
