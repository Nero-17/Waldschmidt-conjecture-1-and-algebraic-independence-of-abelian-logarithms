import Q484.CrystalFull.JetLabelDouble
import Q484.CrystalFull.JetLabelHenselY

namespace Q484.CrystalFull
open IsLocalRing Polynomial WeierstrassCurve
set_option maxHeartbeats 1600000

theorem jetLabelFlexRoot {A : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] (W : WeierstrassCurve A) (unit : IsUnit (3:A))
    (x : ResidueField A) (hx : jetLabelFlex (W.map (residue A)) x = 0)
    (hd : jetLabelCubic (W.map (residue A)) x ≠ 0) :
    ∃ a : A, jetLabelFlex W a = 0 ∧ residue A a = x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  let f : A[X] := X^4 + C u * (C W.b₂*X^3 + C (3*W.b₄)*X^2 + C (3*W.b₆)*X + C W.b₈)
  have hm : f.Monic := by
    unfold f
    apply monic_X_pow_add
    compute_degree!
  have h (a : A) : 3 * f.eval a = jetLabelFlex W a := by
    simp only [f,eval_add,eval_mul,eval_C,eval_pow,eval_X,jetLabelFlex]
    rw [mul_add,← mul_assoc,hu,one_mul]
    ring
  have he : 3 * residue A u = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (residue A) hu
  have h₀ : f.eval₂ (residue A) x = 0 := by
    obtain ⟨a,rfl⟩ := (show Function.Surjective (residue A) from residue_surjective) x
    rw [eval₂_at_apply]
    have hh := congrArg (residue A) (h a)
    simp only [jetLabelFlex,b₂,b₄,b₆,b₈,WeierstrassCurve.map,map_add,map_mul,map_sub,
      map_pow,map_ofNat] at hh hx
    exact (mul_eq_zero.mp (hh.trans hx)).resolve_left (left_ne_zero_of_mul_eq_one he)
  have h₁ : f.derivative.eval₂ (residue A) x ≠ 0 := by
    have eq : f.derivative.eval₂ (residue A) x = jetLabelCubic (W.map (residue A)) x := by
      simp [f,derivative_mul,derivative_pow,jetLabelCubic,map_ofNat]
      <;> ring_nf
      <;> linear_combination ((residue A W.b₂)*x^2+2*(residue A W.b₄)*x+residue A W.b₆)*he
    exact eq.trans_ne hd
  obtain ⟨a,ha,hr⟩ := jetLabelSimpleRoot f hm x h₀ h₁
  exact ⟨a,by rw [← h,ha,mul_zero],hr⟩

end Q484.CrystalFull
