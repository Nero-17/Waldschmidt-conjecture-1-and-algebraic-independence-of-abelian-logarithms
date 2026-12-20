import Q484.SignedFull.SingleSamplingIndex26
import Q484.SignedFull.SingleSmallStop28
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 2500000
private theorem pullChoiceCore28 {κ : Type} [Fintype κ] [DecidableEq κ]
    {b d p k : ℕ} (hk : 0 < k) (hb : 0 < b) (hp : p.Prime)
    (j : ℕ → ℕ) (hj : ∀ᶠ t in atTop, j t < d)
    (forms : ℕ → Set (κ → ℤ)) (scalar : κ) (x : κ → ℂ) (hx : x scalar ≠ 0)
    (ranks : ∀ᶠ t in atTop, 0 < Module.finrank ℤ (integralSolutions (forms t)) ∧
      Module.finrank ℤ (integralSolutions (forms t)) ≤ d)
    (stop : ∀ᶠ t in atTop, ∀ f : κ → ℤ, (∀ y, |f y| ≤ cutoff b t (j t)) →
      ‖integralForm ℂ f x‖ < stageError d (level b d t) (j t) →
      ∀ z ∈ equationSpace ℂ (forms t), integralForm ℂ f z = 0) :
    let pool := fun t => primeWindowSet (window b t (j t))
    ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
        ConditionedAt scalar x (forms t) (pool t) p k (stageSize d (level b d t) (j t)) (q t) := by
  intro pool
  have sample : ∀ᶠ t in atTop, ∃ q, ConditionedAt scalar x (forms t) (pool t) p k
      (stageSize d (level b d t) (j t)) q :=
    actual_sampling scalar x hx hb p k hp hk hj
      (show (0:ℝ) < 1 by norm_num) pool (Eventually.of_forall fun t => by
        refine ⟨fun l hl => ⟨(primeWindow_mem hl).1.le,(primeWindow_mem hl).2.1⟩,
          fun l hl => (primeWindow_mem hl).2.2, ?_⟩
        rw [one_mul]
        exact le_rfl) forms ranks stop
  obtain ⟨q,hq⟩ := choose_nat_eventually sample
  refine ⟨fun t => sampledIndex (forms t) (pool t) (q t), q, ?_, ?_⟩
  · exact conditioned_scales (e:=scalar) (x:=x) (F:=forms) (P:=pool) (p:=p) (k:=k) (q:=q) hb hj hq
  · exact hq.mono fun t ht => ⟨rfl,ht⟩

theorem singlePullChoice28 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r b d p : ℕ} (hr : 0 < r) (hb : 0 < b) (hp : p.Prime)
    (j : ℕ → ℕ) (hj : ∀ᶠ t in atTop, j t < d)
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (F : ℕ → Set ((Fin (2*r) → Col I J) → ℤ))
    (forms : ℕ → Set ((Fin (2*r) → SingleCol I J) → ℤ))
    (w : Col I J → ℂ) (hw : w Col.scalar ≠ 0) :
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    let x := selectTensor ℂ (2*r) (pureCoordinates (2*r) w)
    let pool := fun t => primeWindowSet (window b t (j t))
    (∀ᶠ t in atTop, 0 < Module.finrank ℤ (integralSolutions (forms t)) ∧
      Module.finrank ℤ (integralSolutions (forms t)) ≤ d) →
    (∀ᶠ t in atTop, ∀ y ∈ equationSpace ℂ (forms t), diagonalTensor ℂ (2*r) y ∈ equationSpace ℂ (F t)) →
    (∀ᶠ t in atTop, ∀ f, (∀ y, |f y| ≤ cutoff b t (j t)) →
      ‖integralForm ℂ f (pureCoordinates (2*r) w)‖ < stageError d (level b d t) (j t) →
      ∀ z ∈ equationSpace ℂ (F t), integralForm ℂ f z = 0) →
    ∃ seq q : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      ∀ᶠ t in atTop, seq t = sampledIndex (forms t) (pool t) (q t) ∧
        ConditionedAt scalar x (forms t) (pool t) p (2*r) (stageSize d (level b d t) (j t)) (q t) := by
  intro scalar x pool ranks back stop
  have hx : x scalar ≠ 0 := by
    change (∏ _ : Fin (2*r), w Col.scalar) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => hw
  refine pullChoiceCore28 (k:=2*r) (by omega) hb hp j hj forms scalar x hx ranks ?_
  filter_upwards [back,stop] with t ht hs
  exact singleSmallStop28 (k:=2*r) (h:=pureCoordinates (2*r) w)
    (F:=F t) (P:=forms t) selectCol collapseCol collapse_select ht hs
#print axioms singlePullChoice28
end Q484.HeightGrid
