import Q484.HeightFull.MarkedArchChange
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

private theorem groundBijective (A : Over (Spec (.of L))) [GrpObj A] [IsCommMonObj A] :
    Function.Bijective (restrictPoints A (fieldPointArrow L L)) := by
  have hid : fieldSpecMap L L = 𝟙 _ := by
    change Spec.map (𝟙 (CommRingCat.of L)) = 𝟙 _
    simp
  let d : Over.mk (𝟙 (Spec (.of L))) ⟶ Over.mk (fieldSpecMap L L) :=
    Over.homMk (𝟙 _) (by change 𝟙 _ ≫ fieldSpecMap L L = 𝟙 _; rw [Category.id_comp,hid])
  have hd : fieldPointArrow L L ≫ d = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change fieldSpecMap L L ≫ 𝟙 _ = 𝟙 _
    rw [Category.comp_id,hid]
  refine ⟨fieldPoints_injective L L A,fun x => ⟨restrictPoints A d x,?_⟩⟩
  change Additive.ofMul (fieldPointArrow L L ≫ d ≫ x.toMul) = x
  rw [← Category.assoc,hd,Category.id_comp]
  rfl

include data σ in
theorem rankStopTowerReadGround (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (Y : E.ambientPoints F) (P : A.points) (b : L)
    (proj : E.project _ Y = restrictPoints A.variety (fieldPointArrow L F) P)
    (beta : rankArchTorusSectionBeta E e s c k Y = algebraMap L F b)
    (nz : P ≠ 0) :
    restrictPoints E.total (changeArrow σ) Y =
      vectorLocalAtZero E e s (restrictPoints A.variety (fieldPointArrow L ℂ) P) +
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (algebraMap L ℂ b) := by
  have hn : E.project _ Y ≠ 0 := by
    rw [proj]
    exact (map_ne_zero_iff _ (fieldPoints_injective L F A.variety)).mpr nz
  have eq : restrictPoints E.total (changeArrow σ) Y =
      vectorLocalAtZero E e s (restrictPoints A.variety (changeArrow σ) (E.project _ Y)) +
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (σ (rankArchTorusSectionBeta E e s c k Y)) :=
    rankArchTorusSectionRead E e s c g₂ data k σ deg hc hs
      (AddMonoidHom.id _) (E.project _) (AddEquiv.refl _) (fun _ => rfl) Y hn
  rw [eq,proj,markedArchIncl,beta,σ.commutes]

include data in
theorem rankStopTowerGround (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {I : Type} (marks : I → A.points) (mult : ℕ) (b : I → L)
    (ind : LinearIndependent ℤ (fun i => mult • marks i)) :
    ∃ Rvec : I → E.points,
      (∀ i, E.project _ (Rvec i) = mult • marks i) ∧
      LinearIndependent ℤ (fun i => E.project _ (Rvec i)) ∧
      ∀ {M : Type} [Field M] [Algebra L M] (τ : M →ₐ[L] ℂ)
        (Y : I → E.ambientPoints M),
        (∀ i, E.project _ (Y i) = restrictPoints A.variety (fieldPointArrow L M) (mult • marks i)) →
        (∀ i, rankArchTorusSectionBeta E e s c k (Y i) = algebraMap L M (b i)) →
        ∀ i, Y i = restrictPoints E.total (fieldPointArrow L M) (Rvec i) := by
  have nz (i : I) : mult • marks i ≠ 0 := ind.ne_zero i
  have nn (i : I) : restrictPoints A.variety (fieldPointArrow L L) (mult • marks i) ≠ 0 :=
    (map_ne_zero_iff _ (fieldPoints_injective L L A.variety)).mpr (nz i)
  choose y hy val using fun i => rankArchGeneratedBase E e s c g₂ data k
    (Algebra.ofId L ℂ) hc hs _ (nn i) (algebraMap L L (b i))
  choose Rvec hR using fun i => (groundBijective E.total).2 (y i)
  have project (i : I) : E.project _ (Rvec i) = mult • marks i := by
    apply fieldPoints_injective L L A.variety
    rw [← hy i,← hR i]
    exact congrArg Additive.ofMul (Category.assoc _ _ _).symm
  refine ⟨Rvec,project,by simpa only [project] using ind,?_⟩
  intro M _ _ τ Y hY hval i
  letI : Algebra M ℂ := τ.toRingHom.toAlgebra
  have : Epi (changeArrow τ).left := fieldSpecMap_epi M ℂ
  apply restrictPoints_injective E.total (changeArrow τ)
  rw [markedArchIncl,rankStopTowerReadGround E e s c g₂ data k τ deg hc hs _ _ _
    (hY i) (hval i) (nz i)]
  have eq := rankStopTowerReadGround E e s c g₂ data k (Algebra.ofId L ℂ) deg hc hs
    _ _ _ (hy i) (val i) (nz i)
  rw [← hR i,markedArchIncl] at eq
  exact eq.symm

#print axioms rankStopTowerGround
end
end Q484.HeightFull

