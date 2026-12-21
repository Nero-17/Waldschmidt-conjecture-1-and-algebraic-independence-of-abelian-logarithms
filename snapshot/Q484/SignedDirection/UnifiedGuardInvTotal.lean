import Q484.SignedDirection.UnifiedGuardInvDiff
import Q484.HeightGrid.StationInverse

namespace Q484.HeightGrid
open Q484.Tensor MvPolynomial
variable {K L V : Type} [Field K] [NormedField L] [IsUltrametricDist L]

noncomputable def unifiedInvTotal (p : ℕ) (c : K) {cut : ℕ}
    (Q : Fin (cut+1) → MvPolynomial V K) :=
  ∑ n ∈ Finset.range (cut+1),
    -(C (c^(n+1) * (((p:K)^3)⁻¹)^n) * xiPower Q n cut)

theorem unifiedInvTotal_degree (p : ℕ) (c : K) {cut : ℕ}
    (Q : Fin (cut+1) → MvPolynomial V K) (hd : ∀ j, (Q j).totalDegree ≤ j.val) :
    (unifiedInvTotal p c Q).totalDegree ≤ cut := by
  unfold unifiedInvTotal
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun n _ => ?_)
  rw [totalDegree_neg]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C,zero_add]; exact xiPower_degree Q hd n cut)

theorem unifiedGuardInvTotal (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (pt : V → L) (cut : ℕ) (c : K) (Q : Fin (cut+1) → MvPolynomial V K)
    (x : L) (hc : g c ≠ 0) (hs : ‖g c‖ ≤ ((p:ℝ)^5)⁻¹)
    (hq : ∀ j, ‖eval pt (MvPolynomial.map g (Q j))‖ ≤ (((p:ℝ)^2)⁻¹)^j.val)
    (h : localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) ((p:L)^3*x)
      (eval pt (MvPolynomial.map g (∑ j, Q j)))) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (x-(g c)⁻¹)⁻¹
      (eval pt (MvPolynomial.map g (unifiedInvTotal p c Q))) := by
  let φ := (eval pt).comp (MvPolynomial.map g)
  let r := ((p:ℝ)^2)⁻¹
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp₁.le)
  have hn : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p,norm_algebraMap',Padic.norm_p]
  have hm : ‖g c * ((p:L)^3)⁻¹‖ ≤ 1 := by
    rw [norm_mul,norm_inv,norm_pow,hn,inv_pow,inv_inv]
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (p:ℝ)^3)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity),mul_one]
    exact pow_le_pow_right₀ hp₁.le (by decide)
  have step (n : ℕ) :
      ‖φ (-(C c^(n+1)*(C (((p:K)^3)⁻¹)*(∑ j,Q j))^n)) -
        φ (-(C (c^(n+1)*(((p:K)^3)⁻¹)^n)*xiPower Q n cut))‖ ≤ r^(cut+1) := by
    have he : C c^(n+1)*(C (((p:K)^3)⁻¹)*(∑ j,Q j))^n =
        C (c^(n+1)*(((p:K)^3)⁻¹)^n)*(∑ j,Q j)^n := by
      rw [mul_pow,map_mul,map_pow,map_pow,mul_assoc]
    rw [he,map_neg,map_neg,neg_sub_neg,norm_sub_rev,← map_sub,← mul_sub,map_mul,norm_mul,map_sub]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · change ‖eval pt (MvPolynomial.map g (C _))‖ ≤ 1
      rw [MvPolynomial.map_C,eval_C,map_mul,map_pow,map_pow,map_inv₀,map_pow,map_natCast,
        pow_succ',mul_assoc,← mul_pow,norm_mul,norm_pow]
      exact mul_le_one₀ (hs.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp₁.le)))
        (by positivity) (pow_le_one₀ (norm_nonneg _) hm)
    · simpa only [one_pow,one_mul] using xiPower_error Q φ IsUltrametricDist.norm_add_le_max
        zero_le_one hr hr₁ (fun j => by rw [one_mul]; exact hq j) n cut
  have hd : ‖φ (unifiedInvDiffPoly p c (∑ j,Q j) cut) - φ (unifiedInvTotal p c Q)‖ ≤ r^(cut+1) := by
    unfold unifiedInvDiffPoly unifiedInvTotal
    rw [map_sum,map_sum,← Finset.sum_sub_distrib]
    generalize Finset.range (cut+1) = t
    induction t using Finset.induction_on with
    | empty => rw [Finset.sum_empty,norm_zero]; positivity
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (step n) ih)
  obtain ⟨ha,hb,he⟩ := unifiedGuardInvDiff p g pt cut c (∑ j,Q j) x hc hs h
  refine ⟨ha,?_,?_⟩
  · have hu := IsUltrametricDist.norm_add_le_max (φ (unifiedInvDiffPoly p c (∑ j,Q j) cut))
      (-(φ (unifiedInvDiffPoly p c (∑ j,Q j) cut) - φ (unifiedInvTotal p c Q)))
    rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at hu
    exact hu.trans (max_le hb (hd.trans (pow_le_one₀ hr hr₁)))
  · rw [← sub_add_sub_cancel _ (φ (unifiedInvDiffPoly p c (∑ j,Q j) cut)) _]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le he hd)

#print axioms unifiedGuardInvTotal
end Q484.HeightGrid
