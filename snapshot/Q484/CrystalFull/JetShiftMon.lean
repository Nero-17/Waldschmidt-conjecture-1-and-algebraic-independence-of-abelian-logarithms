import Mathlib

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]

noncomputable def jetShiftMon (a b : σ → K) (d : σ →₀ ℕ) : PowerSeries K :=
  d.prod fun i n => (C (a i) + X * C (b i))^n

theorem jetShiftMon_add (a b : σ → K) (d e : σ →₀ ℕ) :
    jetShiftMon a b (d+e) = jetShiftMon a b d * jetShiftMon a b e := by
  classical
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem jetShiftMon_bound (a b : σ → K) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1) (d : σ →₀ ℕ) (n : ℕ) :
    ‖coeff n (jetShiftMon a b d)‖ ≤ if n ≤ d.degree then r^(d.degree-n) else 0 := by
  classical
  induction d using Finsupp.induction generalizing n with
  | zero =>
    cases n <;> simp [jetShiftMon,coeff_one]
  | single_add i m d _ hne ih =>
    clear hne
    induction m generalizing n with
    | zero => simpa using ih n
    | succ m hm =>
      rw [Finsupp.single_add,add_comm (Finsupp.single i m),add_assoc,jetShiftMon_add,
        map_add,Finsupp.degree_single]
      have h : jetShiftMon a b (Finsupp.single i 1) = C (a i) + X*C (b i) := by
        simp [jetShiftMon]
      rw [h,add_mul,mul_assoc,map_add,coeff_C_mul]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      apply max_le
      · rw [norm_mul]
        refine (mul_le_mul (ha i) (hm n) (norm_nonneg _) hr).trans ?_
        split <;> split
        · rw [show 1 + (Finsupp.single i m + d).degree - n =
              (Finsupp.single i m + d).degree - n + 1 by omega,pow_succ,mul_comm]
        · omega
        · rw [mul_zero]; positivity
        · rw [mul_zero]
      · cases n with
        | zero => simp; positivity
        | succ k =>
          rw [coeff_succ_X_mul,coeff_C_mul,norm_mul]
          refine (mul_le_mul (hb i) (hm k) (norm_nonneg _) zero_le_one).trans ?_
          rw [one_mul,Nat.add_comm 1,Nat.add_sub_add_right]
          simp

end Q484.CrystalFull
