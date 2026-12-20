import Q484.HeightFull.MarkedUniformContinuous
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
noncomputable def markedPivotParam (x : A.pointsOver ℂ) : ℂ :=
  if h : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 then
    -pivotRatios e 2 x h 0 / pivotRatios e 2 x h 1 else 0

theorem markedPivotParam_eq (u : ℂ →+ A.pointsOver ℂ)
    {S X Y : ℂ → ℂ}
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])
    (z : ℂ) (hz : S z ≠ 0) : -2 * X z / Y z = markedPivotParam e (u z) := by
  rw [markedPivotParam,dif_pos (mem z hz),coords z hz]
  change -2 * X z / Y z = -X z / (Y z / 2)
  rw [div_div_eq_mul_div]
  ring
#print axioms markedPivotParam_eq
end Q484.HeightFull

