import Q484.HeightFull.RankArchTorusSectionRead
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

theorem rankArchGeneratedBaseChart (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (P : A.pointsOver F) (hP : P.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2) (b : F) :
    ∃ Y : E.ambientPoints F, E.project _ Y = P ∧ rankArchTorusSectionBeta E e s c k Y = b := by
  let x := sectionValueAt E e s 2 P hP
  let v : Fin E.degree → F := fun _ => b * algebraMap L F c
  let Y := x + E.ambientKernel F v
  have zero : E.project _ (E.ambientKernel F v) = 0 := by
    apply (E.exactness _ _).mpr
    exact ⟨fun j => (Scheme.ΓSpecIso (.of F)).inv (v j),rfl⟩
  have proj : E.project _ Y = P := by
    unfold Y x
    rw [map_add,zero,add_zero,sectionValueAt_project E e s hs]
  have val : vectorAt E Y x = v := vectorAt_unique E Y x v (by unfold Y; abel)
  refine ⟨Y,proj,?_⟩
  unfold rankArchTorusSectionBeta
  rw [proj]
  dsimp only
  rw [dif_pos hP,val]
  exact mul_div_cancel_right₀ b ((map_ne_zero_iff _ (algebraMap L F).injective).mpr hc)

include data σ in
theorem rankArchGeneratedBase (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (P : A.pointsOver F) (hne : P ≠ 0) (b : F) :
    ∃ Y : E.ambientPoints F, E.project _ Y = P ∧ rankArchTorusSectionBeta E e s c k Y = b := by
  apply rankArchGeneratedBaseChart E e s c k hc hs P _ b
  let y := restrictPoints A.variety (changeArrow σ) P
  have hy : y ≠ 0 := by
    letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
    exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr hne
  apply (change_mem σ _ P.toMul).mp
  change y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2
  obtain ⟨z,hz⟩ := data.onto y
  rw [← hz]
  exact (data.chart z (by rwa [hz])).choose
#print axioms rankArchGeneratedBase
end
end Q484.HeightFull
