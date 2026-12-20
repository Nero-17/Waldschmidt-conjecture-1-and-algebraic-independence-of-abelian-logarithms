import Q484.SignedFull.DirectGridFactorCost
namespace Q484.HeightGrid.Direct
open Q484.Scales Filter

theorem raw_length_le (k : ℕ) : k*(k*(3*2^k)) ≤ (2*k)*(3*2^(2*k)) := by
  calc
    k*(k*(3*2^k)) ≤ (2*k)*(2^k*(3*2^k)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le))
    _ = _ := by rw [two_mul k,pow_add]; ring

theorem eventual_raw_length_product {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    ∀ᶠ i in atTop, let m := seq i
    ∀ {n len : ℕ}, n ≤ d^k*⌈(X m)^3⌉₊^k*gridS k m → len ≤ k*(k*(3*2^k)) →
      ((len:ℝ)+1)*((n:ℝ)+2) ≤ (auxU k m:ℝ) := by
  filter_upwards [eventual_grid_product scale hk d ((2*k)*(3*2^(2*k)))] with i h
  intro m n len hn hl
  exact h hn (hl.trans (raw_length_le k))

#print axioms raw_length_le
#print axioms eventual_raw_length_product
end Q484.HeightGrid.Direct
