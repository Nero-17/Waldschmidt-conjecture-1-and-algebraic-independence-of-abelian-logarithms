import Q484.SingleCrystal.ChainWindowChart
import Q484.JointCrystal.CurvePureTower
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height Q484.Height.MarkedProjection Q484.HeightGrid
set_option maxHeartbeats 1100000
theorem chainSelectChart {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F ℂ]
    [DecidableEq F] {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {C : EllipticChart J} {P : FW.Periods} {Λ η : ℤ × ℤ →+ ℂ} {i : I}
    {W : WeierstrassCurve.Affine K}
    (c : WindowChart C P Λ η i W F) (d : CurveBetti W F)
    {S X Y : ℂ → ℂ}
    (aff : ∀ z, S z ≠ 0 → ∃ h, d.exp z = .some (X z) (Y z/2) h)
    (zeros : ∀ z, S z = 0 ↔ d.exp z = 0)
    (hs : C.S = S) (hx : C.X = X) (hy : C.Y = Y) :
    ∀ z, c.u z = d.exp z := by
  subst S X Y
  intro z
  by_cases h : C.S z = 0
  · exact ((c.zeroes z).mp h).trans ((zeros z).mp h).symm
  obtain ⟨_,hu⟩ := c.aff z h
  obtain ⟨_,hv⟩ := aff z h
  exact hu.trans hv.symm
#print axioms chainSelectChart
end Q484.JointCrystal
