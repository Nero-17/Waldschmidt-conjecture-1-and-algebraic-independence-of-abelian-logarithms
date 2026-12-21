import JPackFlexScaled
import JPackFlexJetDirections
namespace Q484.N28
open Q484.Katz Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]

noncomputable def flexLift {R : Type} [CommRing R] (φ : K →+* R)
    (W V : WeierstrassCurve K) (x : R) : WeierstrassCurve R :=
  ⟨φ W.a₁ + φ V.a₁*x, φ W.a₂ + φ V.a₂*x, φ W.a₃ + φ V.a₃*x,
    φ W.a₄ + φ V.a₄*x, φ W.a₆ + φ V.a₆*x⟩

set_option maxHeartbeats 2600000 in
theorem flexJetInvariants (a r s t u : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0)
    (n : ℕ) :
    let x := PowerSeries.C ((2 : K)^n) * PowerSeries.X
    let W := flexLift PowerSeries.C (flexCenter s u) (flexDirection r u) x
    PowerSeries.C (u^4/12) * W.c₄ = Polynomial.aeval x (entry77LegA a) ∧
    PowerSeries.C (u^6/216) * W.c₆ = Polynomial.aeval x (entry77LegB a) := by
  intro x W
  let V := flexLift Polynomial.C (flexCenter s u) (flexDirection r u) Polynomial.X
  have hev (y : K) := flex_scaled_invariants a r s t u (a+y) ht hst hs hu hu0
  have ha : Polynomial.C (u^4/12) * V.c₄ = entry77LegA a := by
    apply Polynomial.funext
    intro y
    have h := (hev y).1
    rw [add_sub_cancel_left] at h
    rw [← h,← div_mul_eq_mul_div]
    simp [V,flexLift,entry77AffineCurve,c₄,b₂,b₄]
  have hb : Polynomial.C (u^6/216) * V.c₆ = entry77LegB a := by
    apply Polynomial.funext
    intro y
    have h := (hev y).2
    rw [add_sub_cancel_left] at h
    rw [← h,← div_mul_eq_mul_div]
    simp [V,flexLift,entry77AffineCurve,c₆,b₂,b₄,b₆]
  rw [← ha,← hb]
  have hC (b : K) : algebraMap K (PowerSeries K) b = PowerSeries.C b := rfl
  simp only [W,V,flexLift,c₄,c₆,b₂,b₄,b₆,map_mul,map_add,map_sub,map_neg,map_pow,
    map_ofNat,Polynomial.aeval_C,Polynomial.aeval_X,hC,and_self]

end Q484.N28
