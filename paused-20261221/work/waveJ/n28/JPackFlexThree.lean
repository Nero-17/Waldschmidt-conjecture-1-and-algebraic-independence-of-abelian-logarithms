import JPackFlexRoot
import Q484.CrystalFull.LegendreShiftActual
import Q484.CrystalFull.JetLabelDouble

namespace Q484.N28
open Q484.Crystal Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine

set_option maxHeartbeats 1200000 in
theorem flex_three {L : Type} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]
    (a : L) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ r s t u : L, t^2 = r*(r-1)*(r-a) ∧ 2*s*t = 3*r^2-2*(1+a)*r+a ∧
      s^2 = 3*r-(1+a) ∧ u^3 = 2*t ∧ u ≠ 0 ∧
      ∃ h : (legendreShiftModel a).toAffine.Nonsingular r t,
        (Point.some r t h : (legendreShiftModel a).toAffine.Point) ≠ 0 ∧
        (3 : ℕ) • (Point.some r t h : (legendreShiftModel a).toAffine.Point) = 0 := by
  obtain ⟨r,s,t,u,ht,hst,hs,hu,hu0⟩ := flex_parameters a ha ha1
  letI : (legendreShiftModel a).IsElliptic := ⟨by
    rw [(legendreShiftModel_invariants a).2.2]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)) (pow_ne_zero 2 (sub_ne_zero.mpr ha1)))⟩
  have h : (legendreShiftModel a).toAffine.Nonsingular r t := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff]
    simp only [legendreShiftModel,toAffine]
    linear_combination ht
  have ne : t ≠ (legendreShiftModel a).toAffine.negY r t := by
    intro hn
    simp only [negY,legendreShiftModel,toAffine] at hn
    apply pow_ne_zero 3 hu0
    rw [hu]
    linear_combination hn
  refine ⟨r,s,t,u,ht,hst,hs,hu,hu0,h,Point.some_ne_zero _,?_⟩
  apply (jetLabelThreeIff _ r t h ne).mpr
  have he : 4*(3*r-(1+a))*(r*(r-1)*(r-a)) = (3*r^2-2*(1+a)*r+a)^2 := by
    rw [← ht,← hs,← hst]
    ring
  simp only [jetLabelFlex,b₂,b₄,b₆,b₈,legendreShiftModel,toAffine]
  linear_combination he

end Q484.N28
