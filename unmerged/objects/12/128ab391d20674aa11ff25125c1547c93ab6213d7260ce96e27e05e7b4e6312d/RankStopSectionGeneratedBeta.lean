import Q484.HeightFull.RankStopSectionExpRead
import Q484.HeightFull.RankArchGeneratedFamily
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
theorem rankStopSectionGeneratedBeta (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I G : Type} [AddCommGroup G] [CharZero F]
    (N : ℕ) (pos : 0 < N) (π : I → G →+ A.pointsOver F) (Q R : G)
    (hQ : N • Q = R) (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0)
    (marks : I → A.points) (b : I → L) (z t : I → ℂ) (mult : ℕ) (Rvec : I → E.points)
    (hmarks : ∀ i, restrictPoints A.variety (fieldPointArrow L F) (marks i) = π i R)
    (hproj : ∀ i, restrictPoints A.variety (changeArrow σ) (π i R) = data.projC (z i))
    (hb : ∀ i, algebraMap L ℂ (b i) = t i - data.ζ (z i))
    (matchY : ∀ {M : Type} [Field M] [Algebra L M] (τ : M →ₐ[L] ℂ)
        (Y : I → E.ambientPoints M),
        (∀ i, E.project _ (Y i) = restrictPoints A.variety (fieldPointArrow L M) (marks i)) →
        (∀ i, rankArchTorusSectionBeta E e s c k (Y i) = algebraMap L M (b i)) →
        ∀ i, mult • Y i = restrictPoints E.total (fieldPointArrow L M) (Rvec i)) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    let cQ : U := ⟨Q,le_sup_left (a:=AddSubgroup.zmultiples Q) (b:=killedBy N G)
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨1,one_smul ℤ Q⟩)⟩
    let cR := N • cQ
    ∃ h : I → U →+ E.ambientPoints F,
      (∀ i x, E.project _ (h i x) = π i x.val) ∧
      (∀ i, rankArchTorusSectionBeta E e s c k (h i cR) = algebraMap L F (b i)) ∧
      (∀ i, restrictPoints E.total (changeArrow σ) (h i (mult • cR)) =
        data.expV (mult • z i,mult • t i)) ∧
      (∀ i, h i (mult • cR) = restrictPoints E.total (fieldPointArrow L F) (Rvec i)) := by
  intro U cQ cR
  have hr : cR.val = R := hQ
  obtain ⟨h,proj,val,_⟩ := rankArchGeneratedFamily E e s c g₂ data k σ hc hs N pos π Q R hQ
    (fun i => algebraMap L F (b i)) free
  have beta := fun i => val i cR hr
  refine ⟨h,proj,beta,?_,?_⟩
  · have nz (i : I) : data.projC (z i) ≠ 0 := by
      letI : Algebra F ℂ := σ.toRingHom.toAlgebra
      have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
      rw [← hproj i]
      apply (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr
      exact fun eq => one_ne_zero (free i 1 (by rw [eq,smul_zero]))
    exact rankStopSectionExpRead E e s c g₂ data k σ deg hc hs (AddMonoidHom.pi h)
      cR z t mult (fun i => by
        change restrictPoints _ _ (E.project _ (h i cR)) = _
        rw [proj,hr,hproj]) nz (fun i => by
          change σ (rankArchTorusSectionBeta E e s c k (h i cR)) = _
          rw [beta,σ.commutes,hb])
  · intro i
    rw [map_nsmul]
    exact matchY σ (fun j => h j cR) (fun j => by rw [proj,hr,hmarks]) beta i
#print axioms rankStopSectionGeneratedBeta
end
end Q484.HeightFull
