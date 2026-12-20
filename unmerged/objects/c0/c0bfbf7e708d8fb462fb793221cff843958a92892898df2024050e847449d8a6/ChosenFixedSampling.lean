import Q484.SignedFull.TotalSampling
namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Q484.Crystal Q484.Readout Q484.Stopping Filter
open scoped Classical
variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem chosenFixedSampling {r b p : ℕ} (hr : 0 < r) (hb : 0 < b) (hp : p.Prime)
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) (j : ℕ → ℕ) :
    let d := Fintype.card (MarkWord I J (2*r))
    (∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t)) →
    let forms := fun t => stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) w)
      (cutoff b t) (stageError d (level b d t)) (j t)
    let pool := scaledPool b j
    let scale := fun t => stageSize d (level b d t) (j t)
    ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, q t ∣ seq t ^ (2*r)) ∧
      (∀ t, ∀ l : ↥(pool t), l.val ∣ seq t ^ (2*r)) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
        ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
          (forms t) (pool t) p (2*r) (scale t) (q t) := by
  intro d stop forms pool scale
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ h => h.1
  obtain ⟨_,_,_,_,sampling⟩ := scaled_marked_sampling r d rfl w hw hb stop p (2*r) hp (by omega)
  obtain ⟨q,sel⟩ := choose_nat_eventually (P := fun t q =>
    ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) w)
      (forms t) (pool t) p (2*r) (scale t) q) sampling
  exact total_sampling hb hj (by omega : 0 < 2*r)
    (fun _ _ h => (Finset.mem_filter.mp h).2) sel

#print axioms chosenFixedSampling
end Q484.Height
