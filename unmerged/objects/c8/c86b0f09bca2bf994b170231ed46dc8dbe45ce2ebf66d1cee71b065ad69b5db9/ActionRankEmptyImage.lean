import Mathlib

open AlgebraicGeometry CategoryTheory
namespace Q484.HeightFull

theorem actionRankEmptyImage {R : Type} [CommRing R] [IsDomain R] {I : Type*}
    (Y : Over (Spec (.of R))) [IsProper Y.hom] (U : I → Y.left.Opens)
    (cover : ∀ y : Y.left, Y.hom y = (⊥ : PrimeSpectrum R) → ∃ i, y ∈ U i) :
    ∃ s : R, s ≠ 0 ∧ ∀ y : Y.left, s ∉ (Y.hom y).asIdeal → ∃ i, y ∈ U i := by
  let Z : Set Y.left := (⋃ i, (U i : Set Y.left))ᶜ
  have hZ : IsClosed Z := (isOpen_iUnion fun i => (U i).isOpen).isClosed_compl
  have ho : IsOpen ((Y.hom '' Z : Set (PrimeSpectrum R))ᶜ) :=
    (Y.hom.isClosedMap _ hZ).isOpen_compl
  have hη : (⊥ : PrimeSpectrum R) ∈ (Y.hom '' Z)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact hy (Set.mem_iUnion.mpr (cover y he))
  obtain ⟨V, ⟨s, rfl⟩, hs, sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp (ho.mem_nhds hη)
  change s ∉ (⊥ : PrimeSpectrum R).asIdeal at hs
  refine ⟨s, fun e => hs (e ▸ (⊥ : PrimeSpectrum R).asIdeal.zero_mem), ?_⟩
  intro y hy
  by_contra h
  exact sub (show Y.hom y ∈ PrimeSpectrum.basicOpen s from hy)
    ⟨y, fun hz => h (Set.mem_iUnion.mp hz), rfl⟩

#print axioms actionRankEmptyImage
end Q484.HeightFull
