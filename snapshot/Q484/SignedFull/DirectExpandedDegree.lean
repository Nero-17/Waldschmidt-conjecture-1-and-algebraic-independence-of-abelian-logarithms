import Q484.SignedFull.DirectGridFactorCost
import Q484.Scales.PhysicalLimit
import Q484.Scales.Absorption

namespace Q484.HeightGrid.Direct
open Q484.Scales Filter Q484.General Q484.Quant Q484.MovingCompare Q484.Smooth

theorem eventual_expanded_degree {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d₀ fixed : ℕ) (cA : ℝ) :
    ∀ᶠ i in atTop, let m := seq i
    ∀ {n len deg : ℕ} {archM : ℝ},
      n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m → len ≤ k*(k*(3*2^k)) →
      (deg:ℝ) ≤ archM →
      archM ≤ ((m:ℝ)*(Δ i:ℝ)^(2*exponent d₀ k))*(smoothR m)^cA →
      n*(len*deg)+fixed ≤ m^3 ∧ (auxU k m)^100*m^3+1 ≤ m^5 := by
  filter_upwards [eventual_grid_factors scale hk d₀ (k*(k*(3*2^k))),
    scale.physical_limit (show 0 < k by omega), scale.precision_square (exponent d₀ k) cA,
    scale.m_top.eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (eventually_ge_atTop fixed)] with i factors hu hs hm hf
  intro m n len deg archM hn hl hd ha
  have hm' : 2 ≤ m := hm
  have hu₀ : 1 ≤ auxU k m := le_trans (by decide : 1 ≤ 1024) hu.1
  have ht : (auxU k m)^100 ≤ m :=
    (Nat.pow_le_pow_right hu₀ (by decide : 100 ≤ 500)).trans hu.2.1
  have hu₁ : auxU k m ≤ m :=
    (Nat.le_self_pow (by decide : 100 ≠ 0) _).trans ht
  have hsize : 3+(len+1)*n ≤ auxU k m := Nat.cast_le.mp (factors hn hl)
  have hprod : n*len+1 ≤ m := by
    rw [add_mul, one_mul, mul_comm len n] at hsize
    omega
  have hdeg : deg ≤ m^2 := by
    have h : (deg:ℝ) ≤ (m:ℝ)^2 := hd.trans (ha.trans hs)
    exact_mod_cast h
  constructor
  · rw [← mul_assoc]
    calc
      _ ≤ n*len*m^2+m^2 := Nat.add_le_add (Nat.mul_le_mul_left _ hdeg)
        (hf.trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))
      _ = (n*len+1)*m^2 := by rw [add_mul, one_mul]
      _ ≤ m*m^2 := Nat.mul_le_mul_right _ hprod
      _ = m^3 := by ring
  · calc
      _ ≤ m*m^3+1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ ht) _
      _ = m^4+1 := by ring
      _ ≤ m^4+m^4 := Nat.add_le_add_left (Nat.one_le_pow 4 m (by omega)) _
      _ = m^4*2 := (mul_two _).symm
      _ ≤ m^4*m := Nat.mul_le_mul_left _ hm'
      _ = m^5 := by ring

#print axioms eventual_expanded_degree
end Q484.HeightGrid.Direct
