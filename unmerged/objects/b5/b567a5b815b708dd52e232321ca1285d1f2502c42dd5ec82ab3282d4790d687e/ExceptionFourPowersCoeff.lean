import Q484.Crystal.ExceptionFourPowers

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [CharZero K]
local notation "P" => MvPolynomial (I × Fin 2) K

theorem fourLeakPowerCoeff {V : Type} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (n : ℕ) (v : ℕ → V)
    (h : ∀ a : K, (∑ i ∈ Finset.range (n+1), a^i • v i) ∈ W)
    (j : ℕ) (hj : j ≤ n) : v j ∈ W := by
  by_contra hn
  obtain ⟨f,hf,hw⟩ := Submodule.exists_le_ker_of_notMem hn
  let p : Polynomial K := ∑ i ∈ Finset.range (n+1),
    Polynomial.C (f (v i)) * Polynomial.X^i
  have hp : p = 0 := by
    apply Polynomial.funext
    intro a
    have ha : f (∑ i ∈ Finset.range (n+1), a^i • v i) = 0 := hw (h a)
    rw [map_sum] at ha
    unfold p
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← ha]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_smul, smul_eq_mul, mul_comm]
  apply hf
  have he := congrArg (fun q : Polynomial K => q.coeff j) hp
  change f (v j) = 0
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.mem_range, Nat.lt_succ_of_le hj] using he

theorem fourLeakPowerPair (W : Submodule K P) (x y z : P) (n j : ℕ) (hj : j ≤ n)
    (h : ∀ a : K, z * (C a * x + y)^n ∈ W) :
    z * (x^j * y^(n-j)) ∈ W := by
  let v : ℕ → P := fun i => (n.choose i : K) • (z * (x^i * y^(n-i)))
  have hv : ∀ a : K, (∑ i ∈ Finset.range (n+1), a^i • v i) ∈ W := by
    intro a
    have e := h a
    rw [add_pow, Finset.mul_sum] at e
    convert e using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, MvPolynomial.smul_eq_C_mul, map_pow, map_natCast, mul_pow]
    ring
  have hn : (n.choose j : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have hf := W.smul_mem (n.choose j : K)⁻¹ (fourLeakPowerCoeff W n v hv j hj)
  simpa [v, smul_smul, hn] using hf

#print axioms fourLeakPowerCoeff
#print axioms fourLeakPowerPair
end
end Q484.Crystal

