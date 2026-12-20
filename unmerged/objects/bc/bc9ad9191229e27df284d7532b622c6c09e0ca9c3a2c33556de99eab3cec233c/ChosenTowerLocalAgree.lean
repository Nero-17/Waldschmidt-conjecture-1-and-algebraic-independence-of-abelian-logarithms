import Q484.HeightFull.ChosenTowerLocalUnique
import Q484.HeightFull.MarkedOrbitLift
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

include data σ in
theorem chosenTowerLocalAgree [CharZero F] (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G : Type} [AddCommGroup G] {N : ℕ} [NeZero N]
    (V : AddSubgroup G) (r : V) (π : G →+ A.pointsOver F)
    (v : G →+ E.ambientPoints F) (h : V →+ E.ambientPoints F)
    (proj : ∀ a, E.project _ (v a) = π a)
    (proj' : ∀ a, E.project _ (h a) = π a.val)
    (nz : π r.val ≠ 0)
    (hb : rankArchTorusSectionBeta E e s c k (h r) = rankArchTorusSectionBeta E e s c k (v r.val))
    (div : ∀ a, ∃ m : ℤ, N • h a = m • h r ∧ N • a.val = m • r.val) :
    ∀ a, h a = v a.val := by
  have hp : (π r.val).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 := by
    let y := restrictPoints A.variety (changeArrow σ) (π r.val)
    have hy : y ≠ 0 := by
      letI : Algebra F ℂ := σ.toRingHom.toAlgebra
      have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
      exact (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr nz
    apply (change_mem σ _ (π r.val).toMul).mp
    change y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2
    obtain ⟨z,hz⟩ := data.onto y
    rw [← hz]
    exact (data.chart z (by rwa [hz])).choose
  have hr := chosenTowerBetaUnique E e s c k deg hc hs (h r) (v r.val) (π r.val)
    (proj' r) (proj r.val) hp hb
  intro a
  apply chosenTowerLiftUnique E e (N:=N) _ _ ((proj' a).trans (proj a.val).symm)
  obtain ⟨m,hm,ha⟩ := div a
  rw [hm,hr,← map_nsmul,ha,map_zsmul]

#print axioms chosenTowerLocalAgree
end
end Q484.HeightFull
