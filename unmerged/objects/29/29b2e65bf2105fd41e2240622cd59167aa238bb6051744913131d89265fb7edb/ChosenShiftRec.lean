import Q484.HeightFull.ChosenTotalSums
namespace Q484.Signed.Direct
open MvPowerSeries
variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 700000

theorem chosenShiftRec (P : ℕ → ℕ → MvPowerSeries (Fin d) K)
    (Q : ℕ → MvPowerSeries (Fin d) K) (u v : Fin d → K)
    (h0 : ∀ n, HasSum (fun h => constantCoeff (P n h)) (constantCoeff (Q n)))
    (hP : ∀ n h j, pderiv j (P n h) =
      C (u j) * P (n+1) h + if h = 0 then 0 else C (v j) * P (n+1) (h-1))
    (hQ : ∀ n j, pderiv j (Q n) = C (u j + v j) * Q (n+1)) :
    ∀ (m : Fin d →₀ ℕ) n, HasSum (fun h => coeff m (P n h)) (coeff m (Q n)) := by
  classical
  intro m n
  induction m using Finsupp.induction generalizing n with
  | zero => simpa only [coeff_zero_eq_constantCoeff] using h0 n
  | single_add j a m hj ha ih =>
    clear hj ha
    induction a generalizing n with
    | zero => simpa using ih n
    | succ a ia =>
      let k := Finsupp.single j a + m
      have hs : HasSum (fun h => coeff k (P (n+1) h)) (coeff k (Q (n+1))) := ia (n+1)
      have ht : HasSum (fun h : ℕ => if h = 0 then 0 else v j * coeff k (P (n+1) (h-1)))
          (v j * coeff k (Q (n+1))) := by
        rw [← hasSum_nat_add_iff' 1]
        simpa using hs.mul_left (v j)
      have he : HasSum (fun h => coeff k (pderiv j (P n h))) (coeff k (pderiv j (Q n))) := by
        simp only [hP,hQ,map_add,coeff_C_mul,add_mul,apply_ite (coeff k),map_zero]
        exact (hs.mul_left (u j)).add ht
      simp only [coeff_pderiv,← Nat.cast_succ] at he
      have hne : ((k j + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k j)
      rw [show Finsupp.single j (a+1) + m = k + Finsupp.single j 1 by
        rw [Finsupp.single_add]; unfold k; ac_rfl]
      simpa only [mul_inv_cancel_right₀ hne] using he.mul_right ((↑(k j + 1) : K)⁻¹)
#print axioms chosenShiftRec
end Q484.Signed.Direct



