import Q484.Height.MarkedChoice
import Q484.Scales.Base
import Q484.Stopping.ActualSampling

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem choose_scaled_marked_sequence (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) :
    ∃ j : ℕ → ℕ, Tendsto (fun t => stageSize d (level b d t) (j t)) atTop atTop ∧
      (∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t)) ∧
      ∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((stageSize d (level b d t) (j t))^4) : ℕ) : ℤ) ∧
        stageError d (level b d t) i ≤ ((2:ℝ)^(2*(stageSize d (level b d t) (j t))^5))⁻¹ := by
  classical
  let P : ℕ → ℕ → Prop := fun t j =>
    markStopped r d w (cutoff b t) (level b d t) j ∧
    ∀ i < j, cutoff b t i ≤ ((2^((stageSize d (level b d t) j)^4) : ℕ) : ℤ) ∧
      stageError d (level b d t) i ≤ ((2:ℝ)^(2*(stageSize d (level b d t) j)^5))⁻¹
  have hex : ∀ᶠ t : ℕ in atTop, ∃ j, P t j := by
    filter_upwards [(level_top b d).eventually
      (eventual_pure_stage (2*r) w .scalar hw d hd), eventually_ge_atTop 1] with t h ht
    obtain ⟨j,hj,hc,hq,_,prev,stop⟩ := h (cutoff b t) (fun i hi => cutoff_le hb ht hi.le)
    exact ⟨j,⟨hj,hc,hq,stop⟩,prev⟩
  let j : ℕ → ℕ := fun t => if h : ∃ i, P t i then Classical.choose h else 0
  have hp : ∀ᶠ t in atTop, P t (j t) := by
    filter_upwards [hex] with t h
    simpa only [j, dif_pos h] using Classical.choose_spec h
  refine ⟨j, tendsto_atTop.2 ?_, hp.mono (fun _ h => h.1), hp.mono (fun _ h => h.2)⟩
  intro N
  filter_upwards [(level_top b d).eventually (eventually_ge_atTop N),
    (level_top b d).eventually (eventually_ge_atTop 1)] with t ht h1
  exact ht.trans (stageSize_ge d (level b d t) (j t) h1)

end Q484.Signed
