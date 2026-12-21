import Q484.HeightFull.ChosenTowerConjugates

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height

theorem rankStopActualChart {L I : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {A : AbelianVariety L} {E : VectorExtension A}
    {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} {c g₂ : L}
    {J : I → Type} [∀ i, IsEmpty (J i)]
    (data : MarkedArchClassical E e s c g₂)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u) :
    let curve := chosenTowerChart (J:=J) E e s c g₂ data hζ
    (∀ z, curve.S z = 0 → deriv curve.S z ≠ 0) ∧
    (∀ z, curve.S z = 0 → ∃ k, z = FW.period data.periods k) := by
  refine ⟨data.h.simple, ?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := (data.exactness z).mp ((data.hz z).mp hz)
  exact ⟨k, hk.symm.trans (data.eq k)⟩

#print axioms rankStopActualChart
end Q484.HeightFull
