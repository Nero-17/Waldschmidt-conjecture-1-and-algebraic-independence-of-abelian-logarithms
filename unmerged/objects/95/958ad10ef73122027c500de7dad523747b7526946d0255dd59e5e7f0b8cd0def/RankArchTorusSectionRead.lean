import Q484.HeightFull.ChosenTowerKernel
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

def rankArchTorusSectionBeta (v : E.ambientPoints F) : F :=
  let y := E.project _ v
  if h : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2 then
    vectorAt E v (sectionValueAt E e s 2 y h) k / algebraMap L F c
  else 0

include data in
theorem rankArchTorusSectionRead (deg : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {G B : Type} [AddCommGroup G] [AddCommGroup B]
    (v : G →+ E.ambientPoints F) (π : G →+ A.pointsOver F)
    (φ : A.pointsOver F ≃+ B) (proj : ∀ g, E.project _ (v g) = π g) :
    let h := (restrictPoints E.total (changeArrow σ)).comp v
    let emb := (restrictPoints A.variety (changeArrow σ)).comp φ.symm.toAddMonoidHom
    ∀ g, φ (π g) ≠ 0 → h g = vectorLocalAtZero E e s (emb (φ (π g))) +
      vectorPairMap E (algebraMap L ℂ) (fun _ => c) (σ (rankArchTorusSectionBeta E e s c k (v g))) := by
  intro h emb g hn
  let y := E.project _ (v g)
  let b := restrictPoints A.variety (changeArrow σ) y
  have hne : b ≠ 0 := by
    letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
    apply (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow σ))).mpr
    rw [show y = π g from proj g]
    exact (map_ne_zero_iff φ φ.injective).mp hn
  have hproj : E.project _ (changePoint E σ (v g)) = b :=
    congrArg Additive.ofMul (Category.assoc (changeArrow σ) (v g).toMul E.projection)
  have hch : (changeArrow σ ≫ y.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2 := by
    change b.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2
    obtain ⟨z,hz⟩ := data.onto b
    rw [← hz]
    exact (data.chart z (by rwa [hz])).choose
  have hy := (change_mem σ _ y.toMul).mp hch
  have hc' : (fun _ : Fin E.degree => c) ≠ 0 := fun hf => hc (congrFun hf k)
  have he : emb (φ (π g)) = b := by
    change restrictPoints A.variety (changeArrow σ) (φ.symm (φ (π g))) = _
    rw [φ.symm_apply_apply,← proj g]
  rw [he]
  exact (vectorOrbitPoint E deg e s hs _ hc' k σ (v g) b _ hproj hne hy
    (by simp only [rankArchTorusSectionBeta,dif_pos hy])).symm
#print axioms rankArchTorusSectionRead
end
end Q484.HeightFull
