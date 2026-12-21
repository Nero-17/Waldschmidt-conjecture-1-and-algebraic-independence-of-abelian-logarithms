import Q484.CrystalFull.JetLabelHalf
import Q484.CrystalFull.JetLabelHenselY

namespace Q484.CrystalFull
open IsLocalRing Polynomial WeierstrassCurve
set_option maxHeartbeats 1800000

variable {A : Type} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]
    (W : WeierstrassCurve A) (unit : IsUnit (4:A))
include unit

theorem jetLabelTwoRoot (x : ResidueField A) (hx : jetLabelCubic (W.map (residue A)) x = 0)
    (hd : jetLabelCubicD (W.map (residue A)) x ≠ 0) :
    ∃ a : A, jetLabelCubic W a = 0 ∧ residue A a = x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  let f : A[X] := X^3 + C u * (C W.b₂*X^2 + C (2*W.b₄)*X + C W.b₆)
  have hm : f.Monic := by
    unfold f
    apply monic_X_pow_add
    compute_degree!
  have h (a : A) : 4 * f.eval a = jetLabelCubic W a := by
    simp only [f,eval_add,eval_mul,eval_C,eval_pow,eval_X,jetLabelCubic]
    rw [mul_add,← mul_assoc,hu,one_mul]
    ring
  have he : 4 * residue A u = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (residue A) hu
  have h₀ : f.eval₂ (residue A) x = 0 := by
    obtain ⟨a,rfl⟩ := (show Function.Surjective (residue A) from residue_surjective) x
    rw [eval₂_at_apply]
    have hh := congrArg (residue A) (h a)
    simp only [jetLabelCubic,b₂,b₄,b₆,WeierstrassCurve.map,map_add,map_mul,map_sub,
      map_pow,map_ofNat] at hh hx
    exact (mul_eq_zero.mp (hh.trans hx)).resolve_left (left_ne_zero_of_mul_eq_one he)
  have h₁ : f.derivative.eval₂ (residue A) x ≠ 0 := by
    have eq : 4 * f.derivative.eval₂ (residue A) x = jetLabelCubicD (W.map (residue A)) x := by
      simp [f,derivative_mul,derivative_pow,jetLabelCubicD,map_ofNat]
      <;> ring_nf
      <;> linear_combination (2*(residue A W.b₂)*x+2*residue A W.b₄)*he
    exact right_ne_zero_of_mul (eq.trans_ne hd)
  obtain ⟨a,ha,hr⟩ := jetLabelSimpleRoot f hm x h₀ h₁
  exact ⟨a,by rw [← h,ha,mul_zero],hr⟩

theorem jetLabelHalfRoot (t : A) (x : ResidueField A)
    (hx : 4*(x-residue A t)^2 = jetLabelCubicD (W.map (residue A)) (residue A t))
    (hd : x ≠ residue A t) :
    ∃ a : A, 4*(a-t)^2 = jetLabelCubicD W t ∧ residue A a = x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  let f : A[X] := X^2 + (C (-2*t)*X + C (t^2-u*jetLabelCubicD W t))
  have hm : f.Monic := by
    unfold f
    apply monic_X_pow_add
    compute_degree!
  have h (a : A) : 4 * f.eval a = 4*(a-t)^2-jetLabelCubicD W t := by
    simp only [f,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination -jetLabelCubicD W t * hu
  have he : 4 * residue A u = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (residue A) hu
  have h₀ : f.eval₂ (residue A) x = 0 := by
    obtain ⟨a,rfl⟩ := (show Function.Surjective (residue A) from residue_surjective) x
    rw [eval₂_at_apply]
    have hh := congrArg (residue A) (h a)
    simp only [jetLabelCubicD,b₂,b₄,WeierstrassCurve.map,map_add,map_mul,map_sub,
      map_pow,map_ofNat] at hh hx
    exact (mul_eq_zero.mp (hh.trans (sub_eq_zero.mpr hx))).resolve_left (left_ne_zero_of_mul_eq_one he)
  have h₁ : f.derivative.eval₂ (residue A) x ≠ 0 := by
    have eq : f.derivative.eval₂ (residue A) x = 2*(x-residue A t) := by
      simp [f,derivative_mul,derivative_pow,map_ofNat]
      <;> ring
    have hn : (2:ResidueField A) ≠ 0 := by
      intro e
      apply left_ne_zero_of_mul_eq_one he
      rw [show (4:ResidueField A) = 2*2 by ring,e,zero_mul]
    exact eq.trans_ne (mul_ne_zero hn (sub_ne_zero.mpr hd))
  obtain ⟨a,ha,hr⟩ := jetLabelSimpleRoot f hm x h₀ h₁
  exact ⟨a,sub_eq_zero.mp (by rw [← h,ha,mul_zero]),hr⟩

end Q484.CrystalFull
