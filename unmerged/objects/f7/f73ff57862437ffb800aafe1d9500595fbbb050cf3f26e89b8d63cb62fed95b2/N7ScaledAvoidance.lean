import Q484.SignedFull.SingleFullSamplingV7
import Q484.Stopping.ActualSampling
import Q484.SignedFull.ScaledRank
import Q484.SignedFull.ScaledPool

namespace Q484.Signed
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical

variable {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 1500000 in
theorem n7ScaledAvoidance (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t))
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    let h := pureCoordinates (2*r) w
    let e := fun _ : Fin (2*r) => (Col.scalar : Col I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ bit : ℕ → ℕ,
      (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(bit t)) ∧
      (∀ q : ℕ, ∀ᶠ t in atTop, 2*(q + bit t*(d+1)) ≤ (P t).card) ∧
      (∀ᶠ t in atTop, (P t).Nonempty) ∧
    ∀ᶠ t in atTop, ∃ q : ℕ,
      ConditionedAt e h (F t) (P t) p k (stageSize d (level b d t) (j t)) q ∧
      let L := ∏ l ∈ P t, l
      let s := primeInts (P t)
      L < 2 ^ (window b t (j t) ^ 2) ∧
        ∀ C : ℤ → Submodule ℤ ((MarkWord I J (2*r)) → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions (F t) ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : (MarkWord I J (2*r)) → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : (MarkWord I J (2*r)) → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d t) (j t) (h e) ≤ ‖integralForm ℂ a h‖ := by
  intro h e F P
  have hj : ∀ᶠ t in atTop, j t < d := stop.mono fun _ hs => hs.1
  obtain ⟨bit,hbit,many,nonempty⟩ := scaled_pool hb hj
  refine ⟨bit,hbit,many,nonempty,?_⟩
  have he : h e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => hw
  refine singleFullSamplingV7 e h he hb p k hp hk hj (show (0:ℝ) < 1 from one_pos) P ?_ F
    (scaled_marked_rank r d hd w hw hb stop) ?_
  · filter_upwards with t
    refine ⟨fun l hl => ?_,fun l hl => (Finset.mem_filter.mp hl).2,by simp [P,scaledPool]⟩
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1
    exact ⟨hl.le,hu⟩
  · exact stop.mono fun _ hs => hs.2.2.2

#print axioms n7ScaledAvoidance
end Q484.Signed

