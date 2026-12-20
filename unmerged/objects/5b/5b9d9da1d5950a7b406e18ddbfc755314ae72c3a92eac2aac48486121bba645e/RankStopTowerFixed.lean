import Q484.HeightFull.RankArchGeneratedAmbient
import Q484.HeightFull.RankArchGeneratedBase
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

private theorem rankStopTowerChange (T : Over (Spec (.of L))) [GrpObj T]
    (g : F ≃ₐ[L] F) (x : schemePoints T (Over.mk (fieldSpecMap L F))) :
    restrictPoints T (changeArrow σ) (g • x) =
      restrictPoints T (changeArrow (σ.comp g.toAlgHom)) x := by
  have eq : changeArrow σ ≫ galoisArrow g = changeArrow (σ.comp g.toAlgHom) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) = _
    rw [← Spec.map_comp]
    rfl
  change Additive.ofMul (changeArrow σ ≫ galoisArrow g ≫ x.toMul) =
    Additive.ofMul (changeArrow (σ.comp g.toAlgHom) ≫ x.toMul)
  rw [← Category.assoc,eq]

include data σ in
theorem rankStopTowerFixed (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (Y : E.ambientPoints F) (πR : A.pointsOver F) (b : F)
    (proj : E.project _ Y = πR) (beta : rankArchTorusSectionBeta E e s c k Y = b)
    (nz : πR ≠ 0) (g : F ≃ₐ[L] F) (hπ : g • πR = πR) (hb : g b = b) :
    g • Y = Y := by
  have read (τ : F →ₐ[L] ℂ) :
      restrictPoints E.total (changeArrow τ) Y =
        vectorLocalAtZero E e s (restrictPoints A.variety (changeArrow τ) πR) +
        vectorPairMap E (algebraMap L ℂ) (fun _ => c) (τ b) := by
    rw [← proj,← beta]
    exact rankArchTorusSectionRead E e s c g₂ data k τ deg hc hs
      (AddMonoidHom.id _) (E.project _) (AddEquiv.refl _) (fun _ => rfl) Y
      (show E.project _ Y ≠ 0 by rwa [proj])
  have he := rankStopTowerChange σ A.variety g πR
  rw [hπ] at he
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
  apply restrictPoints_injective E.total (changeArrow σ)
  rw [rankStopTowerChange σ E.total g Y,read,read,← he]
  rw [show (σ.comp g.toAlgHom) b = σ b from congrArg σ hb]

include data σ in
theorem rankStopTowerFixedFamily (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I G : Type} [AddCommGroup G] (U : AddSubgroup G) (R : G) (r : U) (hr : r.val = R)
    (π : I → G →+ A.pointsOver F) (h : I → U →+ E.ambientPoints F) (b : I → L)
    (proj : ∀ i x, E.project _ (h i x) = π i x.val)
    (beta : ∀ i, rankArchTorusSectionBeta E e s c k (h i r) = algebraMap L F (b i))
    (free : ∀ i (m : ℤ), m • π i R = 0 → m = 0)
    (g : F ≃ₐ[L] F) (hπ : ∀ i, g • π i R = π i R) :
    ∀ i, g • h i r = h i r := by
  intro i
  have nz : π i R ≠ 0 := fun eq => one_ne_zero (free i 1 (by rw [eq,smul_zero]))
  exact rankStopTowerFixed E e s c g₂ data k σ deg hc hs (h i r) (π i R)
    (algebraMap L F (b i)) (by rw [proj,hr]) (beta i) nz g (hπ i) (g.commutes _)

#print axioms rankStopTowerFixedFamily
#print axioms rankStopTowerFixed
end
end Q484.HeightFull

