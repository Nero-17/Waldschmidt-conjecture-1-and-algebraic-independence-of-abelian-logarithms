import Q484.MixedSlots.ThreeShiftPeriods
import Q484.JointCrystal.Entry75ReferencePresentation
import Q484.Crystal.TraceCount
namespace Q484.MixedSlots
open Q484.Crystal Q484.JointCrystal
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem threeShiftSamePair (p q : PeriodPair) (h : p.lattice = q.lattice) (z : ℂ) :
    ℘[p] z = ℘[q] z ∧ ℘'[p] z = ℘'[q] z := by
  constructor
  · rw [← p.weierstrassPExcept_add 0,← q.weierstrassPExcept_add 0]
    unfold PeriodPair.weierstrassPExcept
    rw [h]
  · unfold PeriodPair.derivWeierstrassP
    rw [h]

theorem threeShiftOrient (a b : ℂ) (orient : 0 < (a/b).im) :
    LinearIndependent ℝ ![a,b] := by
  have nz : b ≠ 0 := by intro h; simp [h] at orient
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h : (g 0 : ℂ)*a + (g 1 : ℂ)*b = 0 := by
    simpa [Fin.sum_univ_two,Complex.real_smul] using hg
  have hh := congrArg (fun u => u / b) h
  simp only [add_div, mul_div_assoc, div_self nz, mul_one, zero_div] at hh
  have hi := congrArg Complex.im hh
  simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,Complex.zero_im] at hi
  have hx := (mul_eq_zero.mp hi).resolve_right orient.ne'
  fin_cases i
  · exact hx
  · simpa [hx,nz] using h

variable {K : Type} [Field K] (L : Type) [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] [IsAlgClosed L] [CharZero L]
  (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization)
  (count : TraceTorsionCount.{0} 0)

include lattice uniform count in
theorem threeShiftCurve (E : WeierstrassCurve.Affine K) [E.IsElliptic] :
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
  refine ⟨⟨exp,Λ,onto,inj,exactness,?_⟩,p,periods,orient,par⟩
  intro n hn
  exact count L (E.baseChange L) n (Nat.pos_of_ne_zero hn) (by simpa using hn)

include lattice uniform count in
theorem threeShiftUniform (E : Fin 3 → WeierstrassCurve.Affine K) [∀ i, (E i).IsElliptic] :
    ∃ (d : ∀ i, CurveBetti (E i) L)
      (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]),
      (∀ i, threeShiftParam d hi i) ∧
      (∀ i, 0 < ((d i).Λ (1,0) / (d i).Λ (0,1)).im) ∧
      (∀ i, (threeShiftPeriods d hi i).det = 2 * Real.pi * Complex.I) := by
  choose d p ran orient par using fun i => threeShiftCurve L lattice uniform count (E i)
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

#print axioms threeShiftUniform
end
end Q484.MixedSlots

