import Q484.HeightGrid.SeriesInverse
import Q484.Tensor.LocalPath
import Q484.Division.ReceivePadic

namespace Q484.HeightGrid
open Q484.Tensor MvPolynomial
variable {K L V : Type} [Field K] [NormedField L] [IsUltrametricDist L]

private theorem invDiff_norm {a : L} (h : ‖a‖ < 1) : 1 ≤ ‖a-1‖ := by
  have hu := IsUltrametricDist.norm_add_le_max a (-(a-1))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_one, norm_neg] at hu
  exact (le_max_iff.mp hu).resolve_left (not_le.mpr h)

theorem unifiedInvDiffLocal {ρ : ℝ} (hr : 0 ≤ ρ) (hr' : ρ < 1) (cut : ℕ)
    {x y c : L} (hc : c ≠ 0) (h₁ : ‖c‖ ≤ 1)
    (hx : ‖c*x‖ ≤ ρ) (hy : ‖c*y‖ ≤ ρ)
    (he : ‖c*(x-y)‖ ≤ ρ^(cut+1)) :
    localPair 1 (ρ^(cut+1)) (x-c⁻¹)⁻¹
      (∑ n ∈ Finset.range (cut+1), -(c^(n+1) * y^n)) := by
  have ha := invDiff_norm (hx.trans_lt hr')
  have hb := invDiff_norm (hy.trans_lt hr')
  have hne : c*y ≠ 1 := by
    intro e
    rw [e,norm_one] at hy
    exact hr'.not_ge hy
  have hna : c*x-1 ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  have hnb : c*y-1 ≠ 0 := sub_ne_zero.mpr hne
  have eq (z : L) : (z-c⁻¹)⁻¹ = c/(c*z-1) := by
    rw [← inv_div,sub_div,mul_div_cancel_left₀ _ hc,one_div]
  have hu : ‖(x-c⁻¹)⁻¹‖ ≤ 1 := by
    rw [eq,norm_div]
    exact (div_le_self (norm_nonneg _) ha).trans h₁
  have hd : ‖(x-c⁻¹)⁻¹ - (y-c⁻¹)⁻¹‖ ≤ ρ^(cut+1) := by
    rw [eq,eq,show c/(c*x-1)-c/(c*y-1) = -(c*(c*(x-y)))/((c*x-1)*(c*y-1)) by
      field_simp; ring,norm_div,norm_neg,norm_mul (c*x-1),norm_mul c]
    exact (div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le ha hb)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h₁).trans he)
  let z := ∑ n ∈ Finset.range (cut+1), -(c^(n+1) * y^n)
  have ht : ‖(y-c⁻¹)⁻¹ - z‖ ≤ ρ^(cut+1) := by
    unfold z
    rw [inverseLayer_identity y c hc hne,norm_div,norm_mul,norm_pow]
    exact (div_le_self (by positivity) hb).trans
      ((mul_le_of_le_one_left (by positivity) h₁).trans (pow_le_pow_left₀ (norm_nonneg _) hy _))
  have herr : ‖(x-c⁻¹)⁻¹-z‖ ≤ ρ^(cut+1) := by
    rw [← sub_add_sub_cancel (x-c⁻¹)⁻¹ (y-c⁻¹)⁻¹ z]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd ht)
  refine ⟨hu,?_,herr⟩
  have h := IsUltrametricDist.norm_add_le_max (x-c⁻¹)⁻¹ (-((x-c⁻¹)⁻¹-z))
  rw [← sub_eq_add_neg,sub_sub_cancel,norm_neg] at h
  exact h.trans (max_le hu (herr.trans (pow_le_one₀ hr hr'.le)))

noncomputable def unifiedInvDiffPoly (p : ℕ) (c : K) (Q : MvPolynomial V K) (cut : ℕ) :=
  ∑ n ∈ Finset.range (cut+1), -(C c^(n+1) * (C (((p:K)^3)⁻¹) * Q)^n)

theorem unifiedGuardInvDiff (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : K →+* L) (pt : V → L) (cut : ℕ) (c : K) (Q : MvPolynomial V K)
    (x : L) (hc : g c ≠ 0) (hs : ‖g c‖ ≤ ((p:ℝ)^5)⁻¹)
    (h : localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) ((p:L)^3*x)
      (eval pt (MvPolynomial.map g Q))) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (x-(g c)⁻¹)⁻¹
      (eval pt (MvPolynomial.map g (unifiedInvDiffPoly p c Q cut))) := by
  have hp₁ : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  have hn : ‖(p:L)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p,norm_algebraMap',Padic.norm_p]
  have hpn : (p:L)^3 ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp (hn.symm ▸ inv_pos.mpr hp₀))
  have hr : ((p:ℝ)^2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp₁ (by decide))
  have hm : ‖g c * ((p:L)^3)⁻¹‖ ≤ ((p:ℝ)^2)⁻¹ := by
    rw [norm_mul,norm_inv,norm_pow,hn,inv_pow,inv_inv]
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (p:ℝ)^3)).trans_eq ?_
    field_simp
  simp only [unifiedInvDiffPoly,map_sum,map_neg,map_mul,map_pow,MvPolynomial.map_C,
    MvPolynomial.eval_C,map_inv₀ g,map_natCast]
  refine unifiedInvDiffLocal (by positivity) hr cut hc
    (hs.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp₁.le))) ?_ ?_ ?_
  · rw [show g c*x = g c*((p:L)^3)⁻¹*((p:L)^3*x) by rw [mul_assoc,inv_mul_cancel_left₀ hpn],norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h.1).trans hm
  · rw [← mul_assoc,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) h.2.1).trans hm
  · rw [show x - ((p:L)^3)⁻¹ * eval pt (MvPolynomial.map g Q) =
        ((p:L)^3)⁻¹ * ((p:L)^3*x - eval pt (MvPolynomial.map g Q)) by
          rw [mul_sub,inv_mul_cancel_left₀ hpn],← mul_assoc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm.trans hr.le)).trans h.2.2

#print axioms unifiedGuardInvDiff
end Q484.HeightGrid

