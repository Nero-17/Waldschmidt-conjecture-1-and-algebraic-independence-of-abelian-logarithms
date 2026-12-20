import Q484.MixedSlots.ThreeShiftPeriods
import Q484.HeightComplex.MarkedArchLegendre



namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

private theorem pairCMRefEtaN6 (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    (hz : ∀ z, (d i).exp z ≠ 0 → data.ζ z = tracePeriodZeta (threeShiftPair d hi i) z) :
    ∃ quasiMap : ℤ × ℤ →+ ℂ, quasiMap = data.quasi ∧
      quasiMap (1,0) = threeShiftPeriods d hi i 1 0 ∧ quasiMap (0,1) = threeShiftPeriods d hi i 1 1 := by
  obtain ⟨quasiMap,shift,h₀,h₁⟩ := threeShiftPeriods_shift d hi i
  refine ⟨quasiMap,?_,h₀,h₁⟩
  let z := (d i).Λ (1,0) / 2
  have hn : (d i).exp z ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := ((d i).exactness z).mp h
    have he : w + w = (1,0) := by
      apply (d i).hinj
      rw [map_add,hw]
      unfold z
      ring
    have h := congrArg Prod.fst he
    change w.1 + w.1 = 1 at h
    omega
  have hs : data.S z ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := (data.exactness z).mp ((data.hz z).mp h)
    rw [hl] at hw
    exact hn (((d i).exactness z).mpr ⟨w,hw⟩)
  apply AddMonoidHom.ext
  intro v
  have hv : (d i).exp (z + (d i).Λ v) ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := ((d i).exactness _).mp h
    exact hn (((d i).exactness z).mpr ⟨w-v,by rw [map_sub,hw,add_sub_cancel_right]⟩)
  have h := data.chartQuasiShift v z hs
  rw [hl,hz _ hv,hz _ hn,shift z hn v] at h
  exact add_left_cancel h

theorem pairCMRefN6 (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    (hz : ∀ z, (d i).exp z ≠ 0 → data.ζ z = tracePeriodZeta (threeShiftPair d hi i) z) :
    !![data.Λ (1,0),data.Λ (0,1);data.quasi (1,0),data.quasi (0,1)] =
      threeShiftPeriods d hi i := by
  obtain ⟨quasiMap,he,h₀,h₁⟩ := pairCMRefEtaN6 data d hi i hl hz
  rw [he] at h₀ h₁
  rw [hl,h₀,h₁]
  rfl

#print axioms pairCMRefN6
end Q484.Crystal.NeroFirstCopy

