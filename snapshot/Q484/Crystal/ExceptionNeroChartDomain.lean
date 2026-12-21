import Q484.Crystal.ExceptionNeroCofiniteOpen

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Filter WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    {V : WeierstrassCurve.Affine L} [V.IsElliptic]
    (A : Over (Spec (.of L))) [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceSchemeChartDomain
    (points : (T ⟶ A) ≃* Multiplicative V.Point)
    {U' : Over (Spec (.of L))} (j : U' ⟶ A)
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (U : Set V.Point) (hu : U ∈ cofinite) :
    ∃ D : A.left.Opens, (D : Set A.left).Nonempty ∧
      Set.range D.ι ⊆ Set.range j.left ∧
      ∀ p : T ⟶ Over.mk (D.ι ≫ A.hom),
        (points (p ≫ Over.homMk D.ι rfl)).toAdd ∈ U := by
  have ne : ∀ᶠ z : V.Point in cofinite, z ≠ 0 := by
    change {z : V.Point | ¬ z ≠ 0}.Finite
    simpa using Set.finite_singleton (0 : V.Point)
  obtain ⟨D, hd, mem⟩ := traceSchemeCofiniteOpen A points
    {z | z ∈ U ∧ z ≠ 0} (Filter.Eventually.and hu ne)
  refine ⟨D, hd, ?_, ?_⟩
  · rw [image]
    rintro _ ⟨y, rfl⟩
    change D.ι y ≠ (1 : T ⟶ A).left (IsLocalRing.closedPoint L)
    intro e
    have eq : D.ι y = pointSupport A (1 : T ⟶ A) :=
      e.trans (congrArg (1 : T ⟶ A).left
        (Subsingleton.elim (α := ↥(Spec (.of L))) _ (⊥ : PrimeSpectrum L)))
    have hy : D.ι y ∈ D := y.property
    have hn := ((mem 1).mp (eq ▸ hy)).2
    exact hn (by rw [map_one]; rfl)
  · intro p
    have hp : pointSupport A (p ≫ Over.homMk D.ι rfl) ∈ D :=
      (p.left (⊥ : PrimeSpectrum L)).property
    exact ((mem _).mp hp).1

#print axioms traceSchemeChartDomain
end Q484.Crystal.NeroFirstCopy
