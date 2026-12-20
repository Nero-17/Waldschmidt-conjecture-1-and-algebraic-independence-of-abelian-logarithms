import Q484.CMGrid25.OrbitChoice
import Q484.CMGrid25.OrbitRank
import Q484.Scales.Paper
import Q484.Main.SelectedSequence

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Scales Filter
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem orbit_selected_sequence (r d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0)
    {b p k : ℕ} (hb : 0 < b) (hp : p.Prime) (hk : 0 < k) :
    ∃ j q : ℕ → ℕ,
      let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
        (cutoff b t) (stageError d (level b d t)) (j t)
      let P := fun t => primeWindowSet (window b t (j t))
      let m := fun t => sampledIndex (F t) (P t) (q t)
      PaperScale m (fun t => degree b t (j t)) ∧
      ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t) ∧
        ConditionedAt (fun _ => Col.scalar) (pureCoordinates (2*r) w) (F t) (P t) p k
          (stageSize d (level b d t) (j t)) (q t) := by
  obtain ⟨j, hN, h⟩ := orbit_choice r d hd w hw hb
  have hj : ∀ᶠ t in atTop, j t < d := h.mono fun _ ht => ht.1.1
  let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
    (cutoff b t) (stageError d (level b d t)) (j t)
  let P := fun t => primeWindowSet (window b t (j t))
  let e : MarkWord I J (2*r) := fun _ => Col.scalar
  have he : pureCoordinates (2*r) w e ≠ 0 := by
    change (∏ _ : Fin (2*r), w .scalar) ≠ 0
    simpa using pow_ne_zero (2*r) hw
  have rank := orbit_rank e (pureCoordinates (2*r) w) he hd F
    (fun t => stageSize d (level b d t) (j t)) hN (h.mono fun _ ht => ht.2)
  have samples := actual_sampling e (pureCoordinates (2*r) w) he hb p k hp hk hj
    (show (0:ℝ) < 1 by norm_num) P (Eventually.of_forall fun t => by
      refine ⟨fun l hl => ⟨(primeWindow_mem hl).1.le, (primeWindow_mem hl).2.1⟩,
        fun l hl => (primeWindow_mem hl).2.2, ?_⟩
      rw [one_mul]
      exact le_rfl) F rank (h.mono fun _ ht => ht.1.2.2.2)
  obtain ⟨q, hq⟩ := choose_nat_eventually samples
  have conditioned : ∀ᶠ t in atTop, ConditionedAt e (pureCoordinates (2*r) w) (F t) (P t) p k
      (stageSize d (level b d t) (j t)) (q t) := hq
  refine ⟨j, q, conditioned_scales hb hj conditioned, ?_⟩
  filter_upwards [h, conditioned] with t ht hq'
  exact ⟨ht.1, hq'⟩

end Q484.Height
