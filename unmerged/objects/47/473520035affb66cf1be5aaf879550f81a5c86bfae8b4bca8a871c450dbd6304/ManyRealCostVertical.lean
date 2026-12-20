import Q484.JointCrystal.ManyRealCostSecant
namespace Q484.JointCrystal
open WeierstrassCurv(W.map ι).toAffine.Affine Q484.Crystal
set_option maxHeartbeats 1900000
variable {O L k : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Field L] [DecidableEq L] [Algebra O L] [IsFractionRing O L] [Field k]
    (r : O →+* k) (W : WeierstrassCurve O) [(W.map r).IsElliptic]
local notation "ι" => algebraMap O L


theorem many_real_cost_vertical (x y u v m : O)
    (h : (W.map ι).toAffine.Nonsingular (ι x) (ι y)) (k' : (W.map ι).toAffine.Nonsingular (ι u) (ι v))
    (hn : ¬ (ι x = ι u ∧ ι y = (W.map ι).toAffine.negY (ι u) (ι v)))
    (hm : ι m = (W.map ι).toAffine.slope (ι x) (ι u) (ι y) (ι v))
    (hx : r x = r u) (hy : r y = (W.map r).toAffin(W.map ι).toAffine.negY (r u) (r v)) : False := by
  obtain ⟨a,b⟩ := many_real_cost_secant _ _ _ _ _ h k' hn
  rw [← hm] at a b
  have h₁ : m*(x-u) = y-v := by
    apply IsFractionRing.injective O L
    rw [map_mul,map_sub,map_sub]
    exact a
  have h₂ : m*(y+v+W.a₁*x+W.a₃) = x^2+x*u+u^2+W.a₂*(x+u)+W.a₄-W.a₁*v := by
    apply IsFractionRing.injective O L
    simp only [map_mul,map_sub,map_add,map_pow]
    exact b
  have he : W.toAffin(W.map ι).toAffine.Equation x y := by
    rw [equation_iff]
    apply IsFractionRing.injective O L
    simp only [map_mul,map_sub,map_add,map_pow]
    exact (equation_iff _ _).mp h.1
  have hr : (W.map r).toAffin(W.map ι).toAffine.Equation (r x) (r y) := by
    rw [equation_iff]
    have t := congrArg r ((equation_iff _ _).mp he)
    simp only [map_mul,map_sub,map_add,map_pow] at t
    exact t
  have hv : r y = r v := by
    have e := congrArg r h₁
    rw [map_mul,map_sub,map_sub,hx,sub_self,mul_zero] at e
    exact sub_eq_zero.mp (W.map ι).toAffine.symm
  rw [← hx,← hv] at hy
  change r y = -r y-r W.a₁*r x-r W.a₃ at hy
  have e := congrArg r h₂
  simp only [map_mul,map_sub,map_add,map_pow,← hx,← hv] at e
  have ns : (W.map r).toAffin(W.map ι).toAffine.Nonsingular (r x) (r y) := (nonsingular_iff_equation _ _).mpr hr
  rcases ((nonsingular_iff _ _).mp ns).2 with h₃ | h₃
  · apply h₃
    change r W.a₁*r y = 3*(r x)^2 + 2*r W.a₂*r x + r W.a₄
    linear_combination e - r m * hy
  exact h₃ hy
end Q484.JointCrystal

