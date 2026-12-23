import Q484.Division.Ramification
open NumberField Module Q484.Division
namespace Q484.Mixed

private theorem u11RootPow (K : Type) [Field K] [NumberField K] :
    Q484.Division.rootDiscr K ^ finrank ℚ K = |(discr K : ℝ)| := by
  unfold Q484.Division.rootDiscr
  rw [one_div]
  exact Real.rpow_inv_natCast_pow (abs_nonneg _) (finrank_pos (R := ℚ) (M := K)).ne'

set_option maxHeartbeats 1200000 in
theorem u11RadNormBound (K L : Type) [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] [IsScalarTower ℚ K L] [IsGalois K L]
    (T : Finset ℕ) (primes : ∀ q ∈ T, Nat.Prime q)
    (W : ℕ → Finset ℕ) (eBase eRel residue different : ℕ → ℕ → ℕ)
    (ef : ∀ q ∈ T, ∑ w ∈ W q, (eRel q w * eBase q w) * residue q w = finrank ℚ L)
    (bound : ∀ q ∈ T, ∀ w ∈ W q, different q w ≤ eRel q w - 1 +
      eRel q w * (eBase q w * (finrank K L).factorization q))
    (positive : ∀ q ∈ T, ∀ w ∈ W q, 0 < eBase q w)
    (tower : |(discr L : ℝ)| = |(discr K : ℝ)| ^ finrank K L *
      ↑(∏ q ∈ T, q ^ (∑ w ∈ W q, different q w * residue q w) : ℕ)) :
    Q484.Division.rootDiscr L ≤ Q484.Division.rootDiscr K * ↑(finrank K L) * ↑(∏ q ∈ T, q) := by
  classical
  let n := finrank K L
  let D := finrank ℚ L
  have hn : 0 < n := finrank_pos
  have hD : 0 < D := finrank_pos
  have localBound (q : ℕ) (hq : q ∈ T) :
      (∑ w ∈ W q, different q w * residue q w) ≤ (n.factorization q + 1) * D := by
    unfold D
    rw [← ef q hq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    have he : eRel q w ≤ eRel q w * eBase q w :=
      Nat.le_mul_of_pos_right _ (positive q hq w hw)
    calc
      _ ≤ (eRel q w * eBase q w + eRel q w * (eBase q w * n.factorization q)) *
          residue q w := Nat.mul_le_mul_right _ ((bound q hq w hw).trans
            (Nat.add_le_add_right ((Nat.sub_le _ _).trans he) _))
      _ = _ := by ring
  have partialProd : (∏ q ∈ T, q ^ n.factorization q) ≤ n := by
    have he : (∏ q ∈ T, q ^ n.factorization q) =
        ∏ q ∈ T ∩ n.primeFactors, q ^ n.factorization q := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro q hq hnot
      have hz : q ∉ n.factorization.support := by
        rw [Nat.support_factorization]
        exact fun h => hnot (Finset.mem_inter.mpr ⟨hq,h⟩)
      rw [Finsupp.notMem_support_iff.mp hz, pow_zero]
    rw [he]
    apply Nat.le_of_dvd hn
    exact (Finset.prod_dvd_prod_of_subset (T ∩ n.primeFactors) n.primeFactors (fun q => q ^ n.factorization q)
      Finset.inter_subset_right).trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn.ne').symm)
  have normBound : (∏ q ∈ T, q ^ (∑ w ∈ W q, different q w * residue q w)) ≤
      (n * ∏ q ∈ T, q)^D := by
    calc
      _ ≤ ∏ q ∈ T, (q ^ n.factorization q * q)^D := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) 
        intro q hq
        rw [← pow_succ, ← pow_mul]
        exact Nat.pow_le_pow_right (primes q hq).pos (localBound q hq)
      _ ≤ _ := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ partialProd) _
  have rhs : 0 ≤ Q484.Division.rootDiscr K * (n : ℝ) * ↑(∏ q ∈ T, q) :=
    mul_nonneg (mul_nonneg (Q484.Division.rootDiscr_nonneg K) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  apply le_of_pow_le_pow_left₀ hD.ne' rhs
  have basePow : Q484.Division.rootDiscr K ^ D = |(discr K : ℝ)| ^ n := by
    unfold D n
    rw [← Module.finrank_mul_finrank ℚ K L, pow_mul, u11RootPow]
  change Q484.Division.rootDiscr L ^ finrank ℚ L ≤ (Q484.Division.rootDiscr K * (n : ℝ) * ↑(∏ q ∈ T, q)) ^ D
  rw [u11RootPow, tower, mul_assoc, mul_pow, basePow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast normBound) (by positivity)

#print axioms u11RadNormBound
end Q484.Mixed
