import Q484.HeightFull.MarkedOrbitFiniteBasis
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    {K : I → Type} {F : Type} [Field F] [NumberField F] [Algebra L F]

theorem markedArchCurveBasis (g₂ g₃ : L)
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (P : ∀ i, K i → A.points) (hn : ∀ i j, (2 : ℕ) • P i j ≠ 0)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (hx : ∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) =
      algebraMap L F (markedX (φ₀ a)))
    (hy : ∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) =
      algebraMap L F (markedY (φ₀ a))) :
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow L F) (P i j)
    let u := fun i j => markedX (φ₀ (marks P i j))
    let t := fun i j => markedY (φ₀ (marks P i j))
    (∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0) ∧
    (∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j)) ∧
    (∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j)) ∧
    (∀ i j, gridParameter (markedShort g₂ g₃) (aff (marks mark i j)) =
      algebraMap L F (-2 * u i j / t i j)) := by
  intro mark u t
  have eq (i) (j : Labels K i) :
      marks mark i j = restrictPoints A.variety (fieldPointArrow L F) (marks P i j) := by
    cases i with
    | inr i => exact Empty.elim j
    | inl i => rfl
  have hu (i) (j : Labels K i) : markedX (aff (marks mark i j)) = algebraMap L F (u i j) := by
    rw [eq]
    exact hx _
  have ht (i) (j : Labels K i) : markedY (aff (marks mark i j)) = algebraMap L F (t i j) := by
    rw [eq]
    exact hy _
  refine ⟨?_,hu,ht,?_⟩
  · intro i j
    have ep : Epi (fieldPointArrow L F).left := fieldSpecMap_epi L F
    rw [eq,← map_nsmul,← map_nsmul,map_ne_zero_iff _ inj,
      map_ne_zero_iff _ (restrictPoints_injective A.variety (fieldPointArrow L F))]
    cases i with
    | inr i => exact Empty.elim j
    | inl i => exact hn i j
  · intro i j
    rw [map_div₀,map_mul,map_neg,map_ofNat,← hu,← ht]
    cases aff (marks mark i j) <;> rfl

#print axioms markedArchCurveBasis
end Q484.HeightFull
