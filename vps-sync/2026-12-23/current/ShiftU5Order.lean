import Mathlib
namespace Q484.Sampling

/-- Frozen choice order. The degree envelope is for the polynomial after
tensoring. The bound on nodes is strict even at the least admissible c. -/
theorem shiftU5Order {Shift Tensor Replacement Grid Space Model : Type}
    (C₁ : ℕ) (valid : ℕ → Shift → Prop)
    (shifts : ∀ T, C₁ + 3 < T → ∃ s, valid T s)
    (rep : Shift → Tensor → Replacement → Prop)
    (replace : ∀ T s, valid T s → ∀ H, ∃ r, rep s H r)
    (degreeExp threshold : Shift → Tensor → Replacement → ℕ)
    (scale radius : ℕ → ℕ) (hr : ∀ l, 1 ≤ radius l)
    (degree : Shift → Tensor → Replacement → ℕ → ℕ)
    (bound : ∀ s H r, rep s H r → ∀ l,
      degree s H r l ≤ scale l * radius l ^ degreeExp s H r)
    (nodes : Grid → ℕ → ℕ)
    (fixed : Shift → Tensor → Replacement → ℕ → Grid → Space → Prop)
    (localModel : Grid → Space → ℕ → Model → Prop)
    (samples : ∀ s H r, rep s H r → ∀ c, threshold s H r ≤ c →
      ∃ grid W, fixed s H r c grid W ∧
        (∀ l, scale l * radius l ^ c < nodes grid l) ∧
        ∀ precision, ∃ m, localModel grid W precision m) :
    ∃ T s, C₁ + 3 < T ∧ valid T s ∧ ∀ H, ∃ r, rep s H r ∧
      ∀ c, max (degreeExp s H r) (threshold s H r) ≤ c →
      ∃ grid W, fixed s H r c grid W ∧
        (∀ l, degree s H r l < nodes grid l) ∧
        (∀ l, scale l * radius l ^ c < nodes grid l) ∧
        ∀ precision, ∃ m, localModel grid W precision m := by
  obtain ⟨s,hs⟩ := shifts (C₁ + 4) (by omega)
  refine ⟨C₁ + 4,s,by omega,hs,?_⟩
  intro H
  obtain ⟨r,hrp⟩ := replace _ s hs H
  refine ⟨r,hrp,?_⟩
  intro c hc
  obtain ⟨hd,ht⟩ := max_le_iff.mp hc
  obtain ⟨grid,W,hf,hn,hm⟩ := samples s H r hrp c ht
  refine ⟨grid,W,hf,?_,hn,hm⟩
  intro l
  exact lt_of_le_of_lt ((bound s H r hrp l).trans
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (hr l) hd))) (hn l)
end Q484.Sampling
