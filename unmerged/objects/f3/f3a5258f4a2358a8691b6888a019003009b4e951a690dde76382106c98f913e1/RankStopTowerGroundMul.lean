import Q484.HeightFull.RankStopTowerGround
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
noncomputable section
variable {L F : Type} [Field L] [NumberField L] [Algebra L ℂ] [Field F] [Algebra L F]
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂)

variable (k : Fin E.degree) (σ : F →ₐ[L] ℂ)

include data in
theorem rankStopTowerGroundMul (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I : Type} [Fintype I] (marks : I → A.points) (mult : ℕ) (b : I → L)
    (ind : LinearIndependent ℤ (fun i => mult • marks i)) :
    ∃ Rvec : I → E.points,
      (∀ i, E.project _ (Rvec i) = mult • marks i) ∧
      LinearIndependent ℤ (fun i => E.project _ (Rvec i)) ∧
      ∀ {M : Type} [Field M] [Algebra L M] (τ : M →ₐ[L] ℂ)
        (Y : I → E.ambientPoints M),
        (∀ i, E.project _ (Y i) = restrictPoints A.variety (fieldPointArrow L M) (marks i)) →
        (∀ i, rankArchTorusSectionBeta E e s c k (Y i) = algebraMap L M (b i)) →
        ∀ i, mult • Y i = restrictPoints E.total (fieldPointArrow L M) (Rvec i) := by
  have lin : LinearIndependent ℤ marks := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp ind
    have eq := congrArg (fun z : A.points => mult • z) ha
    simpa only [Finset.smul_sum,smul_zero,smul_comm (mult : ℕ)] using eq
  obtain ⟨R,hR,_,matchY⟩ := rankStopTowerGround E e s c g₂ data k deg hc hs marks 1 b
    (by simpa only [one_smul] using lin)
  have proj (i : I) : E.project _ (mult • R i) = mult • marks i := by
    rw [map_nsmul,hR,one_smul]
  refine ⟨fun i => mult • R i,proj,by simpa only [proj] using ind,?_⟩
  intro M _ _ τ Y hY hval i
  rw [matchY τ Y (by simpa only [one_smul] using hY) hval i,map_nsmul]
#print axioms rankStopTowerGroundMul
end
end Q484.HeightFull
