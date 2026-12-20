import Q484.Main.SelectedSequence
namespace Q484.Stopping
open Filter Q484.Main Q484.Scales
open scoped Classical
theorem singleFullSamplingV7 {κ : Type} [Fintype κ] [DecidableEq κ]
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
    ∀ᶠ r in atTop, ∃ q : ℕ,
      ConditionedAt e h (F r) (P r) p k (stageSize d (level b d r) (j r)) q ∧
      let L := ∏ l ∈ P r, l
      let s := primeInts (P r)
      L < 2 ^ (window b r (j r) ^ 2) ∧
        ∀ C : ℤ → Submodule ℤ (κ → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions (F r) ⊔ C l = ⊤) →
        ∀ N : ℤ, 0 < N → ∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < N) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, a i * v i) →
        ‖(N : ℂ) * h e / L‖ * radius d (level b d r) (j r) (h e) ≤ ‖integralForm ℂ a h‖ := by
  have hy := along_stages hj (P := fun r i => p < window b r i)
    (fun i _ => (window_top hb i).eventually (eventually_gt_atTop p))
  have hchoice := conditioned_prime e h he hb p hj
    (w := fun r => Module.finrank ℤ (integralSolutions (F r)))
    (hw.mono fun _ hr => hr.2) hc P hP F hs
  filter_upwards [hP, hw, hj, hy, hchoice, scaled_sampling (d := d) e h he hb k]
    with r hpool hwr hjr hlarge hq hsamp
  obtain ⟨_,hL,q,hprime,hpq,hlt,hm,hm',ha⟩ := hq
  obtain ⟨hN,hqN,hd,hqm⟩ := sampling_modulus (P r) q _ k hpool.2.1 hprime hwr.1 hk
  refine ⟨q,?_,hL,ha⟩
  refine ⟨hprime,hpq,hlt,hm,hm',hN,hqN,hd,?_⟩
  intro C hC S
  let : ∀ l : ↥(P r), Fact l.val.Prime := fun l => ⟨hpool.2.1 _ l.property⟩
  obtain ⟨hi,hcop⟩ := actual_index e (P r) hqN hd (F r) C hC p hp hprime hpq.ne
    (fun hmem => hlarge.not_ge (hpool.1 p hmem).1) (fun hmem => (hlt q hmem).false)
  refine ⟨hi,hcop,?_⟩
  intro _ _
  obtain ⟨hprod,hpos,_,_⟩ := primeInts_spec hpool.2.1
  have hmultiples := poolPullback_multiple (P r) C
  have hsum := poolPullback_sup (P r) C (F r) (integralSolutions (F r))
    (fun _ hv => hv) hC
  have hsep := ha _ hmultiples hsum _ (Nat.cast_pos.mpr hN)
  simp only [Int.cast_natCast] at hsep
  exact hsamp (j r) hjr _ S (primeInts (P r)) (poolPullback (P r) C)
    hmultiples _ q hprod (Finset.prod_pos hpos) hprime.pos
    (poolPullback_sampling (P r) C e hqN hd) hsep _
    (index_card_multiplicative S _ hi) hm hL.le hqm le_rfl

#print axioms singleFullSamplingV7
end Q484.Stopping

