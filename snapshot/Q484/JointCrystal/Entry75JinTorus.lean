import Q484.JointCrystal.Entry75JinTorusCut
namespace Q484.HeightGrid
open Q484.HeightDisk Q484.Tensor MvPolynomial NormedSpace
noncomputable section
variable {F L V : Type} [Field F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2500000

def jinTorusPoly (ρ s : F) (S : PowerSeries F) (i j : V) (cut : ℕ) (sign : Bool) :=
  C (if sign then ρ else ρ⁻¹) *
    jetCut (jinTorusLayer (fun n => (n.factorial:F)⁻¹) (if sign then s else -s) j) (2*cut+1) *
    jetCut (jinTorusLayer (fun n => PowerSeries.coeff n (if sign then S else S⁻¹)) 1 i) (2*cut+1)

theorem jinPairMul {a b c d : L} {δ : ℝ} (h : localPair 1 δ a b) (k : localPair 1 δ c d) :
    localPair 1 δ (a*c) (b*d) := by
  refine ⟨by rw [norm_mul]; exact mul_le_one₀ h.1 (norm_nonneg _) k.1,
    by rw [norm_mul]; exact mul_le_one₀ h.2.1 (norm_nonneg _) k.2.1,?_⟩
  rw [show a*c-b*d=(a-b)*c+b*(c-d) by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  rw [norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) k.1).trans h.2.2)
    ((mul_le_of_le_one_left (norm_nonneg _) h.2.1).trans k.2.2)

theorem entry75JinTorus (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (ρ s : F) (S : PowerSeries F) (i j : V) (pt : V → L) (cut : ℕ)
    (hρ : ‖g ρ‖ = 1) (hs : UnitBound ((p:ℝ)^5) (PowerSeries.map g S))
    (hq : ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) (hg : ‖g s * pt j‖ ≤ ((p:ℝ)^2)⁻¹)
    (Y : F) (he : g Y = g ρ * exp (g s * pt j) * hValue (PowerSeries.map g S) (pt i))
    (sign : Bool) :
    localPair 1 ((((p:ℝ)^2)⁻¹)^(cut+1)) (g (if sign then Y else Y⁻¹))
      (eval pt (MvPolynomial.map g (jinTorusPoly ρ s S i j cut sign))) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hc : PowerSeries.constantCoeff S ≠ 0 := by
    intro h
    have h' := hs.1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,h,map_zero] at h'
    exact zero_ne_one h'
  have hi : PowerSeries.map g S⁻¹ = (PowerSeries.map g S)⁻¹ := by
    have h₁ : PowerSeries.map g S * PowerSeries.map g S⁻¹ = 1 := by
      rw [← map_mul,PowerSeries.mul_inv_cancel _ hc,map_one]
    exact left_inv_eq_right_inv (by rw [mul_comm]; exact h₁)
      (PowerSeries.mul_inv_cancel _ (hs.1.trans_ne one_ne_zero))
  have hs' : UnitBound ((p:ℝ)^5) (PowerSeries.map g (if sign then S else S⁻¹)) := by
    cases sign
    · simp only [Bool.false_eq_true,if_false,hi]
      exact hs.inv (one_le_pow₀ hp1.le)
    · exact hs
  have hg' : ‖g (if sign then s else -s) * pt j‖ ≤ ((p:ℝ)^2)⁻¹ := by
    cases sign <;> simpa only [Bool.false_eq_true,if_false,if_true,map_neg,neg_mul,norm_neg] using hg
  have e : g (if sign then Y else Y⁻¹) =
      g (if sign then ρ else ρ⁻¹) * exp (g (if sign then s else -s) * pt j) *
        hValue (PowerSeries.map g (if sign then S else S⁻¹)) (pt i) := by
    cases sign
    · have hu := hs.hValue_inv (p := (p:ℝ)) (by exact_mod_cast hp.out.two_le) hq
      simp only [Bool.false_eq_true,if_false,map_inv₀,he,mul_inv,map_neg,neg_mul,hi,
        exp_neg_of_mem_ball L (jinTorusExpBall p _ hg),eq_inv_of_mul_eq_one_right hu]
    · exact he
  rw [e,jinTorusPoly,map_mul,map_mul,map_mul,map_mul,MvPolynomial.map_C,eval_C]
  refine jinPairMul (jinPairMul ?_ (jinTorusExp p g _ j pt cut hg')) (jinTorusH p g _ i pt cut hs' hq)
  have hr : ‖g (if sign then ρ else ρ⁻¹)‖ = 1 := by cases sign <;> simp [hρ]
  exact ⟨hr.le,hr.le,by rw [sub_self,norm_zero]; positivity⟩

#print axioms entry75JinTorus
end
end Q484.HeightGrid
