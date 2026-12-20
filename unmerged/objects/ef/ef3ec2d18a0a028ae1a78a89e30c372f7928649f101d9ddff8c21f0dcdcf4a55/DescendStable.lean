import Q484.HeightFull.ActionSubSplit

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry ProductBase TopologicalSpace
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
  [IsGalois L K] [IsAlgClosed K] [CharZero K]
  {B : AbelianVariety L} {Z : Scheme} {j : Z ⟶ pullback B.variety.hom (fieldSpecMap L K)}

theorem descendStable [IsClosedImmersion j]
    (hs : ∀ σ : K ≃ₐ[L] K, ∀ y : B.pointsOver K,
      σ • y ∈ baseSupport B K ⁻¹' Set.range j ↔ y ∈ baseSupport B K ⁻¹' Set.range j)
    (orbit : ∀ x y : B.pointsOver K,
      pullback.fst B.variety.hom (fieldSpecMap L K) (baseSupport B K x) =
      pullback.fst B.variety.hom (fieldSpecMap L K) (baseSupport B K y) →
      ∃ σ : K ≃ₐ[L] K, σ • x = y)
    (x : B.pointsOver K) :
    baseSupport B K x ∈ Set.range j ↔
      pullback.fst B.variety.hom (fieldSpecMap L K) (baseSupport B K x) ∈ Set.range (j ≫ pullback.fst _ _) := by
  let π := pullback.fst B.variety.hom (fieldSpecMap L K)
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,congrArg (fun t => π t) hz⟩
  rintro ⟨z,hz⟩
  have : IsIntegralHom (fieldSpecMap L K) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap L K)))
    rw [IsIntegralHom.SpecMap_iff]
    exact fun z => Algebra.IsIntegral.isIntegral z
  have : IsClosedImmersion (baseLift B K x ≫ pullback.snd B.variety.hom
      (fieldSpecMap L K)) := by
    rw [baseLift_snd]
    infer_instance
  have : IsClosedImmersion (baseLift B K x) :=
    IsClosedImmersion.of_comp (baseLift B K x) (pullback.snd _ _)
  have hp : IsClosed ({π (baseSupport B K x)} : Set B.variety.left) := by
    have he : Set.range (baseLift B K x ≫ π) = {π (baseSupport B K x)} := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        rw [show t = (⊥ : PrimeSpectrum K) from Subsingleton.elim (α := PrimeSpectrum K) _ _]
        rfl
      · rintro (rfl : y = π (baseSupport B K x))
        exact ⟨(⊥ : PrimeSpectrum K),rfl⟩
    rw [← he]
    exact (baseLift B K x ≫ π).isClosedMap.isClosed_range
  haveI := LocallyOfFiniteType.jacobsonSpace (pullback.snd B.variety.hom (fieldSpecMap L K))
  have hc := j.isClosedEmbedding.isClosed_range.inter (hp.preimage π.continuous)
  obtain ⟨t,⟨ht,he⟩,htc⟩ := nonempty_inter_closedPoints
    (show (Set.range j ∩ π ⁻¹' {π (baseSupport B K x)}).Nonempty from
      ⟨j z,⟨z,rfl⟩,hz⟩) hc.isLocallyClosed
  obtain ⟨y,rfl⟩ := baseSupport_of_closed B K t htc
  obtain ⟨σ,hσ⟩ := orbit y x he
  rw [← hσ]
  exact (hs σ y).mpr ht

#print axioms descendStable
end Q484.HeightFull

