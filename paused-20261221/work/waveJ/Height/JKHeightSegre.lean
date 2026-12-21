import JHeightField
import Q484.HeightSilvermanGeometric

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K)) (a b : Fin n)
    (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)

/-- A single field for the normalized Segre coordinates of (z,-z).
The pivot row and column recover both original affine charts. -/
theorem segreChartField :
    ∃ (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      (∀ i, T.val (w (i,b)) = pivotRatios e a z ha i) ∧
      (∀ j, T.val (w (a,j)) = pivotRatios e b (-z) hb j) ∧
      (∀ i j, w (i,j) = w (i,b) * w (a,j)) := by
  obtain ⟨T,hT,w,hw⟩ := heightCoordinatesField
    (fun p : Fin n × Fin n => pivotRatios e a z ha p.1 * pivotRatios e b (-z) hb p.2)
  have hw' (i j : Fin n) : T.val (w (i,j)) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j := hw (i,j)
  have col (i : Fin n) : T.val (w (i,b)) = pivotRatios e a z ha i := by
    rw [hw', pivotRatios_diag, mul_one]
  have row (j : Fin n) : T.val (w (a,j)) = pivotRatios e b (-z) hb j := by
    rw [hw', pivotRatios_diag, one_mul]
  refine ⟨T,hT,w,?_,col,row,?_⟩
  · exact T.val.injective ((col a).trans ((pivotRatios_diag e a z ha).trans (map_one T.val).symm))
  · intro i j
    apply T.val.injective
    change T.val (w (i,j)) = T.val (w (i,b) * w (a,j))
    rw [map_mul, col, row, hw']

theorem segreChartTransition (c d : Fin n)
    (hc : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K c)
    (hd : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K d)
    (i j : Fin n) :
    (pivotRatios e a z ha c * pivotRatios e b (-z) hb d) *
      (pivotRatios e c z hc i * pivotRatios e d (-z) hd j) =
      pivotRatios e a z ha i * pivotRatios e b (-z) hb j := by
  rw [mul_mul_mul_comm, pivotRatios_change e a c z ha hc i,
    pivotRatios_change e b d (-z) hb hd j]

end Q484.AddChange
