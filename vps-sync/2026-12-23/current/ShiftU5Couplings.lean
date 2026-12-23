import ShiftU5Registers
namespace Q484.Sampling

/-- The Fourier inversion factor is paid once. Every truncated
differential term has denominator dividing the same integer. -/
theorem u5CouplingDenominator (N d k L c T : ℕ) (r : ℕ) (hr : r ≤ T) :
    N^(d*k*L) * c^r * r.factorial ∣ N^(d*k*L) * c^T * T.factorial :=
  mul_dvd_mul (mul_dvd_mul (dvd_refl _) (pow_dvd_pow c hr))
    (Nat.factorial_dvd_factorial hr)

/-- In all Fourier blocks the same scalar multiplies every differential
term. Only powers below the auxiliary cutoff can survive. -/
theorem u5CouplingBlock {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (D : Module.End K V) (T : ℕ) (stop : D^T = 0) (ζ : K)
    (a : ℕ → K) (v : V) (n : ℕ) (hn : T ≤ n) :
    (∑ r ∈ Finset.range n, a r • ((D^r) (ζ • v))) =
      ζ • (∑ r ∈ Finset.range T, a r • ((D^r) v)) := by
  rw [← Finset.sum_subset (Finset.range_mono hn)
    (f := fun r => a r • ((D^r) (ζ • v))) (by
      intro r _ hr
      have h : T ≤ r := Nat.le_of_not_gt (by simpa using hr)
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
      simp [pow_add,stop])]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul,smul_comm]

/-- At most d*T/J of the monomials per register are in the last T layers. -/
theorem u5CouplingLoss (J T d : ℕ) (hT : T ≤ J) (hJ : 0 < J) :
    J * ((J-1+d).choose d - (J-T-1+d).choose d) ≤
      d*T * (J-1+d).choose d := by
  by_cases hd : d = 0
  · subst d; simp
  have aux (t : ℕ) (ht : t ≤ J) :
      J * ((J-1+d).choose d - (J-t-1+d).choose d) ≤
        d*t * (J-1+d).choose d := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (by omega)
      by_cases h : t+1 = J
      · rw [h]
        exact Nat.mul_le_mul (show J ≤ d * J by simpa using Nat.mul_le_mul_right J (show 1 ≤ d by omega)) (Nat.sub_le _ _)
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hd
      subst d
      have mono := Nat.choose_le_choose m
        (by omega : J-(t+1)-1+(m+1) ≤ J-1+m)
      have step : (J-t-1+(m+1)).choose (m+1) =
          (J-(t+1)-1+(m+1)).choose (m+1) + (J-(t+1)-1+(m+1)).choose m := by
        rw [show J-t-1+(m+1) = J-(t+1)-1+(m+1)+1 by omega,
          Nat.choose_succ_succ,add_comm]
      have last : J * (J-1+m).choose m ≤ (m+1) * (J-1+(m+1)).choose (m+1) := by
        rw [show J-1+(m+1) = J-1+m+1 by omega, mul_comm (m+1), ← Nat.add_one_mul_choose_eq]
        exact Nat.mul_le_mul_right _ (by omega)
      have sub : (J-1+(m+1)).choose (m+1) - (J-(t+1)-1+(m+1)).choose (m+1) ≤
        ((J-1+(m+1)).choose (m+1) - (J-t-1+(m+1)).choose (m+1)) +
          (J-1+m).choose m := by omega
      refine (Nat.mul_le_mul_left J sub).trans ?_
      rw [mul_add, Nat.mul_succ (m+1) t, add_mul]
      exact Nat.add_le_add prev last
  exact aux T hT
end Q484.Sampling
