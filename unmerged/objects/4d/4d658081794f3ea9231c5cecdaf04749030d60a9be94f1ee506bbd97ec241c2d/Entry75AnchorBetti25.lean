import Q484.JointCrystal.Entry75AnchorModel25
import Q484.MixedSlots.ThreeShiftUniform

namespace Q484.JointCrystal
open Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2400000

open scoped PeriodPair
section
variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
  (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)

include lattice uniform in
private theorem anchorCurve25 (E : WeierstrassCurve.Affine K) [E.IsElliptic] (givenBetti : CurveBetti E L) :
    ∃ (d : CurveBetti E L) (p : PeriodPair), Set.range d.Λ = (p.lattice : Set ℂ) ∧
      0 < (d.Λ (1,0) / d.Λ (0,1)).im ∧
      ∀ v ∉ p.lattice,
        let W := (E.baseChange L).baseChange ℂ
        let x := ℘[p] v - W.b₂ / 12
        let y := (℘'[p] v - W.a₁*x - W.a₃) / 2
        ∃ hn : W.toAffine.Nonsingular x y, d.exp v = .some x y hn := by
  let W := (E.baseChange L).baseChange ℂ
  letI : (E.baseChange L).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact (WeierstrassCurve.IsElliptic.isUnit (W:=E)).map (algebraMap K L)
  letI : W.IsElliptic := by
    constructor
    simp only [W,WeierstrassCurve.baseChange,WeierstrassCurve.map_Δ]
    exact ((WeierstrassCurve.IsElliptic.isUnit (W:=E)).map (algebraMap K L)).map (algebraMap L ℂ)
  obtain ⟨p,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,coord⟩ := entry75ShortCover uniform _ _ p h₂ h₃
  obtain ⟨exp,onto,hker,par⟩ := entry75LongExp W π p surj ker
    (fun v hv => ⟨entry75ShortNonsingularOfLong W p h₂ h₃ v hv,coord v hv _⟩)
  obtain ⟨Λ,inj,periods,orient⟩ := entry75OrientedPeriods p
  have exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v := by
    intro v
    rw [hker]
    change v ∈ (p.lattice : Set ℂ) ↔ v ∈ Set.range Λ
    rw [periods]
  refine ⟨⟨exp,Λ,onto,inj,exactness,givenBetti.ha⟩,p,periods,orient,par⟩

include lattice uniform in
private theorem anchorUniform25 (E : Fin 3 → WeierstrassCurve.Affine K) [∀ i, (E i).IsElliptic] (givenBetti : ∀ i, CurveBetti (E i) L) :
    ∃ (d : ∀ i, CurveBetti (E i) L)
      (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]),
      (∀ i, threeShiftParam d hi i) ∧
      (∀ i, 0 < ((d i).Λ (1,0) / (d i).Λ (0,1)).im) ∧
      (∀ i, (threeShiftPeriods d hi i).det = 2 * Real.pi * Complex.I) := by
  choose d p ran orient par using fun i => anchorCurve25 L lattice uniform (E i) (givenBetti i)
  let hi := fun i => threeShiftOrient _ _ (orient i)
  refine ⟨d,hi,?_,orient,?_⟩
  · intro i
    have he : (threeShiftPair d hi i).lattice = (p i).lattice :=
      SetLike.coe_injective ((threeShiftPeriods_range d hi i).symm.trans (ran i))
    intro v hv
    have h := threeShiftSamePair _ _ he v
    dsimp only
    rw [h.1,h.2]
    exact par i v (by rwa [← he])
  · intro i
    have leg := entry75AnalyticHalf (d i).exp (d i).Λ (d i).hinj (d i).exactness
      (threeShiftPair d hi i) (threeShiftPeriods_range d hi i) (orient i)
    rw [Matrix.det_fin_two]
    change (d i).Λ (1,0) * (2 * tracePeriodZeta (threeShiftPair d hi i) ((d i).Λ (0,1) / 2)) -
      (d i).Λ (0,1) * (2 * tracePeriodZeta (threeShiftPair d hi i) ((d i).Λ (1,0) / 2)) = _
    linear_combination 4 * leg


end
theorem entry75AnchorBetti25 {K : Type} [Field K] (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)

    (E : Fin 3 → WeierstrassCurve.Affine K) [∀ j, (E j).IsElliptic]
    (givenBetti : ∀ j, CurveBetti (E j) L) (i : Fin 3) (h₁ : (E i).a₁ = 0) (h₂ : (E i).a₂ = 0) (h₄ : (E i).a₄ = 0) :
    ∃ (d : ∀ j, CurveBetti (E j) L)
      (hi : ∀ j, LinearIndependent ℝ ![(d j).Λ (1,0),(d j).Λ (0,1)]),
      (∀ j, threeShiftParam d hi j) ∧
      (∀ j, 0 < ((d j).Λ (1,0) / (d j).Λ (0,1)).im) ∧
      (∀ j, (threeShiftPeriods d hi j).det = 2 * Real.pi * Complex.I) ∧
      ∀ u : ℂ, u^2 + u + 1 = 0 → pairCMShortModelN6 d hi i u ∧
      ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
        (∀ j : Fin 2, u * (d i).Λ (if j = 0 then (1,0) else (0,1)) =
          (d i).Λ (R 0 j,R 1 j)) ∧
        !![1+2*u, (0:ℂ); 0, -(1+2*u)] * threeShiftPeriods d hi i =
          threeShiftPeriods d hi i * (1 + (2 : ℕ) • R).map (Int.castRingHom ℂ) := by
  obtain ⟨d,hi,param,orient,det⟩ := anchorUniform25 L lattice uniform E givenBetti
  exact ⟨d,hi,param,orient,det,fun u hu => entry75AnchorModel25 d hi i h₁ h₂ h₄ (param i) u hu⟩

#print axioms entry75AnchorBetti25
end Q484.JointCrystal

