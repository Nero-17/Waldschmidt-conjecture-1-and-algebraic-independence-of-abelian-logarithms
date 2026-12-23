import JPackFlexScaled
import JPackFlexJetDirections
namespace Q484.N28
open Q484.Katz Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]

noncomputable def flexLift {R : Type} [CommRing R] (φ : K →+* R)
    (W V : WeierstrassCurve K) (x : R) : WeierstrassCurve R :=
  ⟨φ W.a₁ + φ V.a₁*x, φ W.a₂ + φ V.a₂*x, φ W.a₃ + φ V.a₃*x,
    φ W.a₄ + φ V.a₄*x, φ W.a₆ + φ V.a₆*x⟩

-- map_c₄ and map_c₆ transport b₂,b₄,b₆ through the same coefficient map.
private theorem lift164Map {R : Type} [CommRing R] (φ : K →+* R)
    (W V : WeierstrassCurve K) (x : R) (e : Polynomial K →+* R)
    (hc : ∀ z, e (Polynomial.C z) = φ z) (hx : e Polynomial.X = x) :
    (flexLift Polynomial.C W V Polynomial.X).map e = flexLift φ W V x := by
  simp only [WeierstrassCurve.map, flexLift, map_add, map_mul, hc, hx]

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
  let P := flexLift Polynomial.C (flexCenter s u) (flexDirection r u) Polynomial.X
  have point (y : K) :
      Polynomial.eval y (Polynomial.C (u^4/12) * P.c₄) = Polynomial.eval y (entry77LegA a) ∧
      Polynomial.eval y (Polynomial.C (u^6/216) * P.c₆) = Polynomial.eval y (entry77LegB a) := by
    let e := Polynomial.evalRingHom y
    have he : P.map e = entry77AffineCurve (flexCenter s u) (flexDirection r u) a (a+y) := by
      rw [show P.map e = flexLift (RingHom.id K) (flexCenter s u) (flexDirection r u) y from
        lift164Map _ _ _ _ e (fun z => Polynomial.eval_C) Polynomial.eval_X]
      simp only [entry77AffineCurve, add_sub_cancel_left, flexLift, RingHom.id_apply]
    have hc (z : K) : e (Polynomial.C z) = z := Polynomial.eval_C
    change e (Polynomial.C (u^4/12) * P.c₄) = _ ∧ e (Polynomial.C (u^6/216) * P.c₆) = _
    simp only [map_mul, hc, ← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₆, he]
    have h := flex_scaled_invariants a r s t u (a+y) ht hst hs hu hu0
    simpa only [add_sub_cancel_left, div_mul_eq_mul_div] using h
  have h4 := Polynomial.funext (fun y => (point y).1)
  have h6 := Polynomial.funext (fun y => (point y).2)
  let f := (Polynomial.aeval x : Polynomial K →ₐ[K] PowerSeries K).toRingHom
  have hc (z : K) : f (Polynomial.C z) = PowerSeries.C z := by
    change Polynomial.aeval x (Polynomial.C z) = _
    rw [Polynomial.aeval_C]
    rfl
  have hf : P.map f = W := lift164Map _ _ _ _ f hc (Polynomial.aeval_X x)
  change _ = f (entry77LegA a) ∧ _ = f (entry77LegB a)
  simp only [← h4, ← h6, map_mul, hc, ← WeierstrassCurve.map_c₄,
    ← WeierstrassCurve.map_c₆, hf]
  exact ⟨True.intro, True.intro⟩

end Q484.N28
