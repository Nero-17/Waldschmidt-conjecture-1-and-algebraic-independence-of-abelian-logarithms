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
  have coord (i : Fin 5) : E (MvPolynomial.X i) =
      PowerSeries.C (b i) + PowerSeries.C (w i) * x := by
    unfold E x
    rw [MvPolynomial.aeval_X,jetShiftLine,Pi.smul_apply,smul_eq_mul,map_mul]
    ring
  have result := flexJetInvariants a r s t u ht hst hs hu hu0 n
  simp only [flexUniversal,c₄,c₆,b₂,b₄,b₆,map_mul,map_add,map_sub,map_neg,map_pow,
    map_ofNat,coord]
  exact result

end Q484.N28
