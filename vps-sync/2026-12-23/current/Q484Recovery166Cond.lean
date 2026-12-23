import JPackFlexJetInvariants
import JPackFlexJetDerivative
namespace Q484.N28
open Q484.Katz Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CharZero K]

noncomputable def flexCoordinates (W : WeierstrassCurve K) : Fin 5 → K :=
  ![W.a₁,W.a₂,W.a₃,W.a₄,W.a₆]

noncomputable def flexUniversal (K : Type) [NormedField K] :
    WeierstrassCurve (MvPolynomial (Fin 5) K) :=
  ⟨MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 3,MvPolynomial.X 4⟩

set_option maxHeartbeats 2200000 in
theorem flexJetLine (a r s t u : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0)
    (n : ℕ) :
    let x := PowerSeries.C ((2 : K)^n) * PowerSeries.X
    let b := flexCoordinates (flexCenter s u)
    let w := flexCoordinates (flexDirection r u)
    let E := MvPolynomial.aeval (jetShiftLine b (((2 : K)^n) • w))
    PowerSeries.C (u^4/12) * E (flexUniversal K).c₄ = Polynomial.aeval x (entry77LegA a) ∧
    PowerSeries.C (u^6/216) * E (flexUniversal K).c₆ = Polynomial.aeval x (entry77LegB a) := by
  intro x b w E
  have hX (i : Fin 5) :
      E.toRingHom (MvPolynomial.X i) =
        PowerSeries.C (b i) + PowerSeries.C (w i) * x := by
    change E (MvPolynomial.X i) = _
    unfold E x
    rw [MvPolynomial.aeval_X, jetShiftLine, Pi.smul_apply, smul_eq_mul,
      map_mul, mul_comm (PowerSeries.C ((2 : K)^n)), mul_assoc]
  have hcurve :
      (flexUniversal K).map E.toRingHom =
        flexLift PowerSeries.C (flexCenter s u) (flexDirection r u) x := by
    simp only [WeierstrassCurve.map, flexUniversal, hX] <;> rfl
  have h := flexJetInvariants a r s t u ht hst hs hu hu0 n
  change PowerSeries.C (u^4/12) * E.toRingHom (flexUniversal K).c₄ = _ ∧
    PowerSeries.C (u^6/216) * E.toRingHom (flexUniversal K).c₆ = _
  rw [← WeierstrassCurve.map_c₄, ← WeierstrassCurve.map_c₆, hcurve]
  exact h

end Q484.N28
