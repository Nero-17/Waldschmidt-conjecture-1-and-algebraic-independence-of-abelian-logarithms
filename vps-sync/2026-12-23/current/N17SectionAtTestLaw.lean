import Q484.JointCrystal.CurveBoxSectionScalar
import Q484.JointCrystal.CurveBoxTestRatio
import Q484.JointCrystal.CurveBoxRegularFrame
import Q484.JointCrystal.CurveBoxFrameOrigin
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 3000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K}
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (U Q : W.Point) (e : CurveBoxSectionIso U Q) (c : W.Point → K)
    (sections : ∀ T : W.Point, T ≠ 0 →
      affineCoords W T false ≠ affineCoords W U false →
      affineCoords W T false ≠ affineCoords W Q false → curveBoxSectionAt U Q e T (c T))
include h₁ h₃ sections

theorem n17_section_test_law :
    CurveBoxTestLaw U Q e c ∧
    ∀ T : W.Point, T ≠ 0 → affineCoords W T false ≠ affineCoords W U false →
      affineCoords W T false ≠ affineCoords W Q false → c T = curveBoxTestRatio U Q e T := by
  obtain ⟨f,hf,_⟩ := curveBoxSectionScalar U Q e
  have canonical := curveBoxTestRatioLaw U Q e
  have compare (T : W.Point) (ht : T ≠ 0)
      (du : affineCoords W T false ≠ affineCoords W U false)
      (dq : affineCoords W T false ≠ affineCoords W Q false) :
      c T = curveBoxTestRatio U Q e T := by
    have orig := curveBoxSectionAt.eval U Q e f hf T _ (sections T ht du dq)
    have canon := curveBoxSectionAt.eval U Q e f hf T _
      (CurveBoxTestLaw.read h₁ h₃ canonical T ht du dq)
    exact curveBoxAtNeg.unique orig canon
  refine ⟨?_,compare⟩
  intro T ht du dq h x a hx ha
  rw [compare T ht du dq]
  exact canonical T ht du dq h x a hx ha

theorem n17_section_test_ordinary (N : ℕ) (P : W.Point)
    (hp : P ≠ 0) (hu : U ≠ 0) (hn : N • P = 0) (hq : N • Q ≠ 0)
    (hne : P ≠ U) (hneg : P ≠ -U) :
    CurveBoxTestLaw U Q e c ∧ c P = curveBoxTestRatio U Q e P := by
  have hq0 : Q ≠ 0 := by
    intro h
    exact hq (by rw [h,smul_zero])
  have hpq : P ≠ Q := by
    intro h
    exact hq (h ▸ hn)
  have hpn : P ≠ -Q := by
    intro h
    rw [h,smul_neg,neg_eq_zero] at hn
    exact hq hn
  obtain ⟨law,compare⟩ := n17_section_test_law h₁ h₃ U Q e c sections
  exact ⟨law,compare P hp (Ne.symm (trace_slope_coordinate W U P hu hp hne hneg))
    (Ne.symm (trace_slope_coordinate W Q P hq0 hp hpq hpn))⟩
#print axioms n17_section_test_law
#print axioms n17_section_test_ordinary
end Q484.JointCrystal
