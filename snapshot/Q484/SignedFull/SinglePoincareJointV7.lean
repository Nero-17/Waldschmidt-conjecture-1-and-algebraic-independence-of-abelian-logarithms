import Q484.SignedFull.SingleJointPowerV7
import Q484.SignedFull.SinglePullStop28
import Q484.SignedFull.ScaledSampling

namespace Q484.Height
open Filter Q484.Main Q484.Signed Q484.Scales Q484.Crystal Q484.Stopping Q484.Readout
open scoped Classical

set_option maxHeartbeats 3500000 in
theorem singlePoincareJointV7 {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (r₀ : ℕ) (x : SingleCol I J → ℂ) (hw : (x ∘ collapseCol) (Col.scalar : Col I J) ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I J (2*r₀))
      markStopped r₀ d (x ∘ collapseCol) (cutoff b t) (level b d t) (j t))
    {k₁ : ℕ} (hk : 2 ≤ k₁) (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I J (2*r₀))
    let h := pureCoordinates (2*r₀) (x ∘ collapseCol)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∀ᶠ t in atTop, ∃ q : ℕ,
      ConditionedAt (selectCol ∘ e) h (F t) (P t) p k₁ (stageSize d (level b d t) (j t)) q ∧
      sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) q = sampledIndex (F t) (P t) q ∧
      ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t)) (P t)
        p k₁ (stageSize d (level b d t) (j t)) q := by
  intro d h e F P
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ hs => hs.1
  have he : h (selectCol ∘ e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hw
  refine singleJointPowerV7 (2*r₀) k₁ e h he hb p hp (by omega) hj
    (show (0:ℝ) < 1 from one_pos) P ?_ F
    (scaled_marked_rank r₀ d rfl (x ∘ collapseCol) hw hb stop)
    (stop.mono fun _ hs => hs.2.2.2) ?_
  · filter_upwards with t
    refine ⟨fun l hl => ?_,fun l hl => (Finset.mem_filter.mp hl).2,by simp [P,scaledPool]⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1
    exact ⟨hl.le,hu⟩
  · filter_upwards [stop] with t hs
    exact singlePullStop28 (2*r₀) (symmetryForms (Col I J) (2*r₀))
      (pureCoordinates (2*r₀) x) (cutoff b t) (stageError d (level b d t)) (j t)
      (by unfold cutoff; exact one_le_pow₀ (by norm_num))
      (by unfold stageError; positivity) hs.2.1

#print axioms singlePoincareJointV7
end Q484.Height
