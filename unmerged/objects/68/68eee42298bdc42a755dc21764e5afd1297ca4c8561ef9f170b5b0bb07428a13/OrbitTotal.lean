import Q484.CMGrid25.OrbitSelected

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Scales Filter
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem orbit_total_sequence (r d : ℕ) (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0)
    {b p k : ℕ} (hb : 0 < b) (hp : p.Prime) (hk : 0 < k) :
    ∃ j q m : ℕ → ℕ,
      let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
        (cutoff b t) (stageError d (level b d t)) (j t)
      let P := fun t => primeWindowSet (window b t (j t))
      (∀ t, NeZero (m t ^ k)) ∧ (∀ t, q t ∣ m t ^ k) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ m t ^ k) ∧
      PaperScale m (fun t => degree b t (j t)) ∧
      ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t) ∧
        m t = sampledIndex (F t) (P t) (q t) ∧
        ConditionedAt (fun _ => Col.scalar) (pureCoordinates (2*r) w) (F t) (P t) p k
          (stageSize d (level b d t) (j t)) (q t) := by
  obtain ⟨j, q, scale, hs⟩ := orbit_selected_sequence r d hd w hw hb hp hk
  let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
    (cutoff b t) (stageError d (level b d t)) (j t)
  let P := fun t => primeWindowSet (window b t (j t))
  obtain ⟨n, hn⟩ := eventually_atTop.mp hs
  let q' := fun t => if n ≤ t then q t else 1
  let m := fun t => if n ≤ t then sampledIndex (F t) (P t) (q t) else ∏ l ∈ P t, l
  have total : ∀ t, NeZero (m t ^ k) ∧ q' t ∣ m t ^ k ∧ ∀ l : ↥(P t), l.val ∣ m t ^ k := by
    intro t
    by_cases ht : n ≤ t
    · obtain ⟨_, _, _, _, _, hpos, hq, hl, _⟩ := (hn t ht).2
      simp only [m, q', if_pos ht]
      exact ⟨⟨hpos.ne'⟩, hq, hl⟩
    · simp only [m, q', if_neg ht]
      have hpos : 0 < ∏ l ∈ P t, l :=
        Finset.prod_pos fun _ hl => (primeWindow_mem hl).2.2.pos
      refine ⟨⟨(pow_pos hpos k).ne'⟩, one_dvd _, fun l => ?_⟩
      exact dvd_pow (Finset.dvd_prod_of_mem (fun l : ℕ => l) l.property) hk.ne'
  have late : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t) ∧
      m t = sampledIndex (F t) (P t) (q' t) ∧
      ConditionedAt (fun _ => Col.scalar) (pureCoordinates (2*r) w) (F t) (P t) p k
        (stageSize d (level b d t) (j t)) (q' t) := by
    filter_upwards [eventually_ge_atTop n] with t ht
    simp only [m, q', if_pos ht]
    exact ⟨(hn t ht).1, trivial, (hn t ht).2⟩
  refine ⟨j, q', m, fun t => (total t).1, fun t => (total t).2.1,
    fun t => (total t).2.2, ?_, late⟩
  have hj : ∀ᶠ t in atTop, j t < d := late.mono fun _ h => h.1.1
  have H := conditioned_scales hb hj (late.mono fun _ h => h.2.2)
  have eq : (fun t => sampledIndex (F t) (P t) (q' t)) =ᶠ[atTop] m :=
    late.mono fun _ h => h.2.1.symm
  refine ⟨H.m_top.congr' eq, H.D_top, ?_, ?_⟩
  · exact H.log_R.congr' (eq.mono fun _ h =>
      congrArg (fun z : ℕ => Real.log (smoothR z)) h) EventuallyEq.rfl
  · exact H.log_D.congr' EventuallyEq.rfl (eq.mono fun _ h =>
      congrArg (fun z : ℕ => Real.log (z : ℝ)) h)

end Q484.Height
