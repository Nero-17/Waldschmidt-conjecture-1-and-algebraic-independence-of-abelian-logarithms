import Q484.SignedFull.SingleFullSamplingV7
import Q484.SignedFull.SingleAvoidV7

namespace Q484.Stopping
open Filter Q484.Main Q484.Scales Q484.Height Q484.Readout Q484.Crystal
open scoped Classical
set_option maxHeartbeats 3000000

theorem singleJointPowerV7 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (k power : ℕ) (e : Fin k → SingleCol I J) (h : (Fin k → Col I J) → ℂ)
    (he : h (selectCol ∘ e) ≠ 0) {b d : ℕ} (hb : 0 < b)
    (p : ℕ) (hp : p.Prime) (hk : 0 < power)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {c : ℝ} (hc : 0 < c) (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ l ∈ P r, window b r (j r) ≤ l ∧
      l ≤ 2 * window b r (j r)) ∧ (∀ l ∈ P r, Nat.Prime l) ∧
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) ≤ ((P r).card : ℝ))
    (F : ℕ → Set ((Fin k → Col I J) → ℤ))
    (hw : ∀ᶠ r in atTop, 0 < Module.finrank ℤ (integralSolutions (F r)) ∧
      Module.finrank ℤ (integralSolutions (F r)) ≤ d)
    (hs : ∀ᶠ r in atTop, ∀ f : (Fin k → Col I J) → ℤ, (∀ y, |f y| ≤ cutoff b r (j r)) →
      ‖integralForm ℂ f h‖ < stageError d (level b d r) (j r) →
      ∀ z ∈ equationSpace ℂ (F r), integralForm ℂ f z = 0)
    (diag : ∀ᶠ r in atTop, ∀ x ∈ integralSolutions (F r),
      diagonalTensor ℤ k (selectTensor ℤ k x) = x) :
    ∀ᶠ r in atTop, ∃ q : ℕ,
      ConditionedAt (selectCol ∘ e) h (F r) (P r) p power (stageSize d (level b d r) (j r)) q ∧
      sampledIndex (singlePullForms28 k (F r)) (P r) q = sampledIndex (F r) (P r) q ∧
      ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 k (F r)) (P r)
        p power (stageSize d (level b d r) (j r)) q := by
  have hy := along_stages hj (P := fun r i => p < window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_gt_atTop p))
  have big := singleFullSamplingV7 (selectCol ∘ e) h he hb p power hp hk hj hc P hP F hw hs
  have small := singleSamplingV7 (d := d) e (fun a => h (selectCol ∘ a)) he hb p power hp hk
  filter_upwards [big,small,hP,hw,hj,hy,diag] with r both sm pool rank jr late eq
  obtain ⟨q,full,hL,ha⟩ := both
  have index := singlePullIndex28 k (F r) eq (P r) q
  refine ⟨q,full,index,?_⟩
  obtain ⟨hq,hpq,hlt,hm,hm',_⟩ := full
  rw [← index] at hm hm'
  have hr := (singlePullEquiv28 k (F r) eq).finrank_eq
  have pos : 0 < Module.finrank ℤ (integralSolutions (singlePullForms28 k (F r))) :=
    hr.symm ▸ rank.1
  exact ⟨hq,hpq,hlt,hm,hm',sm (j r) jr (P r) _ q pool.2.1
    (fun mem => late.not_ge (pool.1 p mem).1) hq hpq hlt pos hL.le hm
    (singleAvoidV7 k (F r) e h (P r) q b d r (j r) ha)⟩

#print axioms singleJointPowerV7
end Q484.Stopping
