import Q484.MixedSlots.ThreeGridPointCostN6
import Q484.MixedSlots.ThreeShiftUniform
import Q484.CrystalFull.DescendThreePeriodsN7

namespace Q484.ChartPhysical
open Q484.Height Q484.Crystal Q484.CrystalFull Q484.JointCrystal
open scoped Classical PeriodPair
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

theorem threeGridZeroPeriodN7 (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) :
    ∃ p, SignedPointPeriod W p := by
  obtain ⟨p,h₂,h₃⟩ := lattice _ _ (entry75LongDiscriminant W)
  obtain ⟨π,surj,ker,coord⟩ := entry75ShortCover uniform _ _ p h₂ h₃
  obtain ⟨exp,onto,hker,par⟩ := entry75LongExp W π p surj ker
    (fun v hv => ⟨entry75ShortNonsingularOfLong W p h₂ h₃ v hv,coord v hv _⟩)
  refine ⟨p,exp,hker,?_,onto⟩
  intro v hv
  obtain ⟨hn,he⟩ := par v hv
  rw [he]
  simp only [affineCoords, Bool.false_eq_true, if_false, if_true]
  constructor <;> ring

theorem threeGridZeroPeriodsN7 {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    (W : ι → WeierstrassCurve F) [∀ i, (W i).IsElliptic]
    (lattice : entry75LatticeExistence) (uniform : entry75ShortUniformization) :
    ∃ S : Finset PeriodPair, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (i : ι) (φ : K →+* ℂ), ∃ L ∈ S,
        SignedPointPeriod (((W i).baseChange K).map φ) L := by
  exact descendThreePeriodsN7 W (fun i σ => threeGridZeroPeriodN7 ((W i).map σ) lattice uniform)

theorem threeGridZeroModelEqN7 {F K K' : Type} [Field F] [Field K] [Field K']
    [Algebra F K] [Algebra F K'] (W : WeierstrassCurve F)
    (φ : K →+* ℂ) (ψ : K' →+* ℂ)
    (h : φ.comp (algebraMap F K) = ψ.comp (algebraMap F K')) :
    (W.baseChange K).map φ = (W.baseChange K').map ψ := by
  unfold WeierstrassCurve.baseChange
  rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map,h]

#print axioms threeGridZeroPeriodN7
#print axioms threeGridZeroPeriodsN7
#print axioms threeGridZeroModelEqN7
end Q484.ChartPhysical
