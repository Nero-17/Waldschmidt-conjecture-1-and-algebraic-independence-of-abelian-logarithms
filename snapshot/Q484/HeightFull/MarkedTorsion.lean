import Q484.AddSection.StandardPoint
import Q484.AddSection.Vector
import Q484.Height.VectorTorsion
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
variable {L : Type} [Field L] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (F : Type) [Field F] [Algebra L F]

include e in
theorem markedProjectSurjective :
    Function.Surjective (E.project (Over.mk (fieldSpecMap L F))) := by
  obtain ⟨s,hs,_⟩ := standardSections E e
  intro y
  have hy : e (y.toMul.left (⊥ : PrimeSpectrum F)) ∈ ⨆ i : Fin 3, U L i := by
    rw [Q484.Projection.ProjectiveChart.cover]
    trivial
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨sectionValueAt E e s i y hi,sectionValueAt_project E e s hs i y hi⟩

include e in
theorem markedTorsionBijective [CharZero F] (N : ℕ) (hN : 0 < N) :
    Function.Bijective (torsionProjection N (E.project (Over.mk (fieldSpecMap L F)))) := by
  apply torsionProjection_bijective N (E.ambientKernel F) _ (ambientKernel_injective E)
    (markedProjectSurjective E e F) _ (rational_nsmul_bijective N hN)
  intro z
  constructor
  · exact fun hz => E.project_ker_le_ambientKernel F hz
  · rintro ⟨v,rfl⟩
    apply (E.exactness _ _).mpr
    exact ⟨fun i => (Scheme.ΓSpecIso (.of F)).inv (v i),rfl⟩

#print axioms markedProjectSurjective
#print axioms markedTorsionBijective
end Q484.HeightFull
