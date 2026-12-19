import Q484.Crystal.ExceptionFourPowers

namespace Q484.Crystal
open MvPolynomial Finset
noncomputable section
variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]
local notation "P" => MvPolynomial (I × Fin 2) K

set_option maxHeartbeats 1000000 in
theorem fourLeakPure_step (t : I → ℕ) (a : I × Fin 2 → K) (i : I) (b : Fin 2) :
    pderiv (i,b) (fourLeakPure (fourEulerUp t i) a) =
      (((t i + 1 : ℕ) : K) * a (i,b)) • fourLeakPure t a := by
  let L : I → P := fun k => C (a (k,0)) * X (k,0) + C (a (k,1)) * X (k,1)
  have dl (k : I) (hk : k ≠ i) : pderiv (i,b) (L k) = 0 := by
    simp [L,Derivation.leibniz,pderiv_X,hk,Ne.symm hk]
  have di : pderiv (i,b) (L i) = C (a (i,b)) := by
    fin_cases b <;> simp [L,Derivation.leibniz,pderiv_X]
  have other (s : Finset I) (hs : i ∉ s) : pderiv (i,b) (∏ k ∈ s, L k ^ t k) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      obtain ⟨hne,hmem⟩ := not_or.mp (mt Finset.mem_insert.mpr hs)
      rw [prod_insert hk, Derivation.leibniz, ih hmem, Derivation.leibniz_pow, dl k (Ne.symm hne)]
      simp
  have de : (∏ k ∈ univ.erase i, L k ^ fourEulerUp t i k) =
      ∏ k ∈ univ.erase i, L k ^ t k := by
    refine prod_congr rfl fun k hk => ?_
    simp [fourEulerUp,(mem_erase.mp hk).1]
  change pderiv (i,b) (∏ k, L k ^ fourEulerUp t i k) = _ • ∏ k, L k ^ t k
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun k => L k ^ t k) (mem_univ i),
    de, Derivation.leibniz,other _ (notMem_erase _ _),Derivation.leibniz_pow,di]
  simp only [fourEulerUp,if_pos rfl,if_true,Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,
    MvPolynomial.smul_eq_C_mul,map_mul,map_natCast,zero_mul,mul_zero,add_zero,zero_add]
  ring

#print axioms fourLeakPure_step
end
end Q484.Crystal
