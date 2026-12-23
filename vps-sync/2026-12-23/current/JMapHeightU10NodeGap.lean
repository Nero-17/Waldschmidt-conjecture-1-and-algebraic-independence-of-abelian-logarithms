import Q484.Stopping.LatticeSampling
namespace Q484.Stopping
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N]

theorem u10NodeGap (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (e : κ) (h : κ → ℂ) (s : Finset ℤ)
    (C : ℤ → Submodule ℤ (κ → ℤ)) (L q : ℕ)
    (hS : ∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) →
      (fun i => (v i : ZMod N)) ∈ S)
    (δ : ℝ)
    (ha : ∀ d : κ → ℤ, d ≠ 0 → (∀ i, |d i| < (N : ℤ)) →
      (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → (N : ℤ) ∣ ∑ i, d i * v i) →
      ‖(N : ℂ) * h e / L‖ * δ ≤ ‖integralForm ℂ d h‖)
    (f a : Multiplicative (κ → ZMod N)) (hfa : latticePair S f = latticePair S a)
    (hne : a ≠ f) : ‖(N : ℂ) * h e / L‖ * δ ≤ ‖latticeNode h f - latticeNode h a‖ := by
  rw [latticeNode_sub]
  refine ha _ (sub_ne_zero.mpr (fun hh => hne (latticeLift_injective hh).symm))
    (latticeLift_diff_lt f a) ?_
  intro v hv hc
  exact (latticePair_eq_iff S f a (latticeLift f - latticeLift a)
    (by intro i; simp only [Pi.sub_apply, Int.cast_sub, latticeLift_cast])).mp hfa v (hS v hv hc)

#print axioms u10NodeGap
end Q484.Stopping
