import Q484.Stopping.ActualSampling
namespace Q484.Stopping
open Filter Q484.Main Q484.Scales
open scoped Classical

set_option maxHeartbeats 2400000 in
theorem u10_uniform_gap {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) {b d : ℕ} (hb : 0 < b)
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {c : ℝ} (hc : 0 < c) (P : ℕ → Finset ℕ)
    (hP : ∀ᶠ r in atTop, (∀ l ∈ P r, window b r (j r) ≤ l ∧
      l ≤ 2 * window b r (j r)) ∧ (∀ l ∈ P r, Nat.Prime l) ∧
      c * (((Finset.Ioc (window b r (j r)) (2 * window b r (j r))).filter
        Nat.Prime).card : ℝ) ≤ ((P r).card : ℝ))
    (F : ℕ → Set (κ → ℤ))
    (hw : ∀ᶠ r in atTop, 0 < Module.finrank ℤ (integralSolutions (F r)) ∧
      Module.finrank ℤ (integralSolutions (F r)) ≤ d)
    (hs : ∀ᶠ r in atTop, ∀ f : κ → ℤ, (∀ y, |f y| ≤ cutoff b r (j r)) →
      ‖integralForm ℂ f h‖ < stageError d (level b d r) (j r) →
      ∀ z ∈ equationSpace ℂ (F r), integralForm ℂ f z = 0) :
    ∀ᶠ r in atTop, ∃ q : ℕ, q.Prime ∧ p < q ∧ (∀ l ∈ P r, l < q) ∧
      let m := q * (∏ l ∈ P r, l) ^ Module.finrank ℤ (integralSolutions (F r))
      let N := m ^ k
      stageSize d (level b d r) (j r) ≤ m ∧ m ≤ 2 * stageSize d (level b d r) (j r) ∧
      0 < N ∧ ∃ (hqN : q ∣ N) (hd : ∀ l : ↥(P r), l.val ∣ N),
        ∀ C : ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val),
          (∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val (F r)) (C l)) →
          let S := samplingSubgroup e (P r) hqN hd C
          S.index = m ∧ ¬ p ∣ m ∧
          (∀ v : κ → ℤ, (q : ℤ) ∣ v e →
            (∀ l ∈ primeInts (P r), v ∈ poolPullback (P r) C l) →
            (fun i => (v i : ZMod N)) ∈ S) ∧
          (∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < (N : ℤ)) →
            (∀ v : κ → ℤ, (q : ℤ) ∣ v e →
              (∀ l ∈ primeInts (P r), v ∈ poolPullback (P r) C l) →
              (N : ℤ) ∣ ∑ i, a i * v i) →
            let δ := ‖(N : ℂ) * h e / (∏ l ∈ P r, l : ℕ)‖ * radius d (level b d r) (j r) (h e)
            δ ≤ ‖integralForm ℂ a h‖ ∧
              ∀ B : ℝ, Real.exp (-B) ≤ δ → Real.exp (-B) ≤ ‖integralForm ℂ a h‖) ∧
          ∀ [NeZero N] [Fintype S], sampledBounds h m k N S := by
  have hy := along_stages hj (P := fun r i => p < window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_gt_atTop p))
  have hchoice := conditioned_prime e h he hb p hj
    (w := fun r => Module.finrank ℤ (integralSolutions (F r)))
    (hw.mono fun _ hr => hr.2) hc P hP F hs
  filter_upwards [hP, hw, hj, hy, hchoice, scaled_sampling (d := d) e h he hb k]
    with r hpool hwr hjr hlarge hq hsamp
  obtain ⟨_,hL,q,hprime,hpq,hlt,hm,hm',ha⟩ := hq
  obtain ⟨hN,hqN,hd,hqm⟩ := sampling_modulus (P r) q _ k hpool.2.1 hprime hwr.1 hk
  refine ⟨q,hprime,hpq,hlt,hm,hm',hN,hqN,hd,?_⟩
  intro C hC S
  let : ∀ l : ↥(P r), Fact l.val.Prime := fun l => ⟨hpool.2.1 _ l.property⟩
  obtain ⟨hi,hcop⟩ := actual_index e (P r) hqN hd (F r) C hC p hp hprime hpq.ne
    (fun hmem => hlarge.not_ge (hpool.1 p hmem).1) (fun hmem => (hlt q hmem).false)
  obtain ⟨hprod,hpos,_,_⟩ := primeInts_spec hpool.2.1
  have hmultiples := poolPullback_multiple (P r) C
  have hsum := poolPullback_sup (P r) C (F r) (integralSolutions (F r))
    (fun _ hv => hv) hC
  have hsep := ha _ hmultiples hsum _ (Nat.cast_pos.mpr hN)
  simp only [Int.cast_natCast] at hsep
  refine ⟨hi,hcop,poolPullback_sampling (P r) C e hqN hd,?_,?_⟩
  · intro a ha' hsize hann δ
    have bound := hsep a ha' hsize hann
    exact ⟨bound,fun _ hb' => hb'.trans bound⟩
  intro _ _
  exact hsamp (j r) hjr _ S (primeInts (P r)) (poolPullback (P r) C)
    hmultiples _ q hprod (Finset.prod_pos hpos) hprime.pos
    (poolPullback_sampling (P r) C e hqN hd) hsep _
    (index_card_multiplicative S _ hi) hm hL.le hqm le_rfl

end Q484.Stopping
