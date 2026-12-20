import Q484.Stopping.ActualSampling
namespace Q484.Stopping
open Filter Q484.Main Q484.Scales
open scoped Classical
set_option maxHeartbeats 3000000
theorem singleSamplingV7 {κ : Type} [Fintype κ] [DecidableEq κ]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) {b d : ℕ} (hb : 0 < b)
    (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    ∀ᶠ r : ℕ in atTop, ∀ j < d, ∀ (P : Finset ℕ) (F : Set (κ → ℤ)) (q : ℕ),
      (∀ l ∈ P, Nat.Prime l) → p ∉ P → q.Prime → p < q → (∀ l ∈ P, l < q) →
      0 < Module.finrank ℤ (integralSolutions F) →
      let L := ∏ l ∈ P, l
      let s := primeInts P
      let m := q * L ^ Module.finrank ℤ (integralSolutions F)
      let N := m ^ k
      L ≤ 2 ^ (window b r j ^ 2) →
      stageSize d (level b d r) j ≤ m →
      (∀ C : ℤ → Submodule ℤ (κ → ℤ),
        (∀ l ∈ s, ∀ v, l • v ∈ C l) → (∀ l ∈ s, integralSolutions F ⊔ C l = ⊤) →
        ∀ n : ℤ, 0 < n → ∀ a : κ → ℤ, a ≠ 0 → (∀ i, |a i| < n) →
        (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → n ∣ ∑ i, a i * v i) →
        ‖(n : ℂ) * h e / L‖ * radius d (level b d r) j (h e) ≤ ‖integralForm ℂ a h‖) →
      0 < N ∧ ∃ (hqN : q ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
        ∀ C : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val),
          (∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l)) →
          let S := samplingSubgroup e P hqN hd C
          S.index = m ∧ ¬ p ∣ m ∧ ∀ [NeZero N] [Fintype S], sampledBounds h m k N S := by
  filter_upwards [scaled_sampling (d := d) e h he hb k] with r hsamp
  intro j hjr P F q hpool hnp hprime hpq hlt hw L s m N hL hm ha
  obtain ⟨hN,hqN,hd,hqm⟩ := sampling_modulus P q _ k hpool hprime hw hk
  refine ⟨hN,hqN,hd,?_⟩
  intro C hC S
  let : ∀ l : ↥P, Fact l.val.Prime := fun l => ⟨hpool _ l.property⟩
  obtain ⟨hi,hcop⟩ := actual_index e P hqN hd F C hC p hp hprime hpq.ne
    hnp (fun hmem => (hlt q hmem).false)
  refine ⟨hi,hcop,?_⟩
  intro _ _
  obtain ⟨hprod,hpos,_,_⟩ := primeInts_spec hpool
  have hmultiples := poolPullback_multiple P C
  have hsum := poolPullback_sup P C F (integralSolutions F)
    (fun _ hv => hv) hC
  have hsep := ha _ hmultiples hsum _ (Nat.cast_pos.mpr hN)
  simp only [Int.cast_natCast] at hsep
  exact hsamp j hjr _ S (primeInts P) (poolPullback P C)
    hmultiples _ q hprod (Finset.prod_pos hpos) hprime.pos
    (poolPullback_sampling P C e hqN hd) hsep _
    (index_card_multiplicative S _ hi) hm hL hqm le_rfl

#print axioms singleSamplingV7
end Q484.Stopping

