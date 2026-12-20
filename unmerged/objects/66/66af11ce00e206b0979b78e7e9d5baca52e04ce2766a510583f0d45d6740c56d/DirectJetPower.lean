import Q484.PositiveSection.ZeroJetStep
import Q484.MixedFull.JetPolynomialCost

namespace Q484.Signed.Direct
open Q484.Readout Q484.PositiveSection Q484.Mixed MvPowerSeries
variable {K : Type} [Field K] [CharZero K] {n : ℕ}
set_option maxHeartbeats 1200000
noncomputable section
def jetOrigin : MvPowerSeries (Fin n) K →ₐ[K] K :=
  { constantCoeff with commutes' := fun a => by change constantCoeff (C a : MvPowerSeries (Fin n) K) = a; simp }

theorem algebraicJet_power (f : MvPowerSeries (Fin n) K) (k : Fin n → ℕ) :
    algebraicJet (fun i => pderiv i) jetOrigin f k =
      coeff (Finsupp.equivFunOnFinite.symm k) f := by
  generalize h : ∑ i, k i = m
  induction m using Nat.strong_induction_on generalizing f k with
  | ind m ih =>
    by_cases hm : m = 0
    · have hz : k = 0 := by
        funext i
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (h.trans hm))
      rw [hz,zeroJetOrigin]
      have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
      rw [h0,coeff_zero_eq_constantCoeff]
      rfl
    apply mul_left_cancel₀ (show (m : K) ≠ 0 by exact_mod_cast hm)
    rw [← h,zeroJetStep,Nat.cast_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    next hi =>
      have hs := congrArg (fun u : Fin n → ℕ => ∑ j, u j) (add_tsub_cancel_of_le hi)
      have ht : (∑ j, (k - Pi.single i 1 : Fin n → ℕ) j) + 1 = m := by
        simpa [Pi.single_apply, Finset.sum_add_distrib, add_comm,h] using hs
      rw [ih _ (by exact Nat.lt_of_succ_le ht.le) _ _ rfl,coeff_pderiv]
      have he : Finsupp.equivFunOnFinite.symm (k - Pi.single i 1) + Finsupp.single i 1 =
          Finsupp.equivFunOnFinite.symm k := by
        apply Finsupp.equivFunOnFinite.injective
        ext j
        have he' := congrFun (add_tsub_cancel_of_le hi) j
        simp [Finsupp.single_apply,Pi.single_apply,add_comm] at he' ⊢
        simpa only [eq_comm (a := i) (b := j)] using he'
      have hj := congrArg (fun x : Fin n →₀ ℕ => x i) he
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hj
      rw [he,← Nat.cast_succ,Nat.succ_eq_add_one,hj,mul_comm]
      rfl
    next hi =>
      have hz : k i = 0 := by
        by_contra hne
        apply hi
        intro j
        by_cases he : i = j
        · subst j
          simpa using Nat.one_le_iff_ne_zero.mpr hne
        simp [Pi.single_apply,he,Ne.symm he]
      rw [hz,Nat.cast_zero,zero_mul]

theorem mixedJetPoly_power {A U : Type} [Fintype A] (W : Fin n → A → MvPolynomial A K)
    (q : U → MvPolynomial A K) (x : A → MvPowerSeries (Fin n) K)
    (hW : ∀ i j, MvPolynomial.aeval x (W i j) = pderiv i (x j))
    (u : U) (k : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k) (MvPolynomial.aeval x (q u)) =
      MvPolynomial.aeval (fun j => constantCoeff (x j)) (mixedJetPoly W q u k) := by
  rw [← algebraicJet_power]
  exact mixedJetPoly_eval W q x (fun i => pderiv i) hW jetOrigin (AlgHom.id K K) u k

#print axioms mixedJetPoly_power
end
end Q484.Signed.Direct
