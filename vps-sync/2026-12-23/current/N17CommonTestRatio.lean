import Q484.JointCrystal.CurveBoxActualFrame
import Q484.JointCrystal.CurveBoxRegularMultiplier
namespace Q484.JointCrystal
open Q484.Crystal Q484.Signed Q484.HeightGrid Filter Topology
set_option maxHeartbeats 4200000
section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} {U Q : W.Point} {e : CurveBoxSectionIso U Q}
    {c : W.Point → K}

theorem n17_common_test_ratio (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (law : CurveBoxTestLaw U Q e c) (T : W.Point) (ht : T ≠ 0)
    (du : affineCoords W T false ≠ affineCoords W U false)
    (dq : affineCoords W T false ≠ affineCoords W Q false) :
    c T = curveBoxTestRatio U Q e T := by
  obtain ⟨x,hx,a,ha⟩ := curveBoxSectionImage U Q e
  have h := curveBoxSlopeNegEquation W h₁ h₃ T ht
  apply mul_right_cancel₀ (curveBoxSectionTest_ne U Q T h du dq)
  exact (law T ht du dq h x a hx ha).symm.trans
    (curveBoxTestRatioLaw U Q e T ht du dq h x a hx ha)

theorem n17_common_test_ratio_torsion (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (law : CurveBoxTestLaw U Q e c) (N : ℕ) (P : W.Point)
    (hP : N • P = 0) (hQ : N • Q ≠ 0) (hp : P ≠ 0) (hu : U ≠ 0)
    (ne : P ≠ U) (neg : P ≠ -U) :
    c P = curveBoxTestRatio U Q e P := by
  have hq : Q ≠ 0 := fun h => hQ (by rw [h,smul_zero])
  exact n17_common_test_ratio h₁ h₃ law P hp
    (trace_slope_coordinate W U P hu hp ne neg).symm
    (trace_slope_coordinate W P Q hp hq
      (fun h => hQ (h.symm ▸ hP)) (by intro h; apply hQ; rw [h,smul_neg,hP,neg_zero]))
end

theorem CurveBoxShort.n17CommonFrame {K V : Type} [NontriviallyNormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t)
    (hX : D.X₀*d.w = PowerSeries.X^2*d.t) (hY : D.Y₀*d.w = PowerSeries.X^3)
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S]
    (π : MvPolynomial Bool K →+* R) (hs : Function.Surjective π)
    (φ : R →+* K) (hφ : ∀ b : M, φ b ≠ 0) (h0 : ∀ f, φ (π f) = MvPolynomial.eval 0 f)
    (ρ : S →+* W.FunctionField)
    (hρ : ∀ f, ρ (algebraMap R S (π f)) = MvPolynomial.aeval (curveBoxOriginCoords W) f)
    (u : S) (hu : curveBoxOriginValue φ hφ u = 1)
    (U Q : W.Point) (q : K) (e : CurveBoxSectionIso U Q)
    (reg : algebraMap K W.FunctionField q * curveBoxSectionFactor U Q e =
      curveBoxOriginCoords W false * ρ u)
    (c : W.Point → K) (law : CurveBoxTestLaw U Q e c) :
    (∀ᶠ t in 𝓝[≠] (0 : K), c (d.germPoint t) = curveBoxTestRatio U Q e (d.germPoint t)) ∧
    CurveBoxRegularFrame U Q q d.germPoint c := by
  obtain ⟨nt,nx,_,tx,_⟩ := D.shortGerm p d h₁ h₃ ht hX hY
  have eq : ∀ᶠ t in 𝓝[≠] (0 : K), c (d.germPoint t) = curveBoxTestRatio U Q e (d.germPoint t) := by
    filter_upwards [nt,curveBoxSlopeAvoid W d.germPoint nx tx U,
      curveBoxSlopeAvoid W d.germPoint nx tx Q] with t hn du dq
    exact n17_common_test_ratio h₁ h₃ law _ hn du dq
  obtain ⟨_,f,g,hg,hf,regular⟩ :=
    D.actualFrame p d h₁ h₃ ht hX hY π hs φ hφ h0 ρ hρ u hu U Q q e reg
  refine ⟨eq,⟨e,law⟩,f,g,hg,hf,?_⟩
  filter_upwards [eq,regular] with t ht0 ht1
  rw [ht0]
  exact ht1

#print axioms n17_common_test_ratio
#print axioms n17_common_test_ratio_torsion
#print axioms CurveBoxShort.n17CommonFrame
end Q484.JointCrystal
