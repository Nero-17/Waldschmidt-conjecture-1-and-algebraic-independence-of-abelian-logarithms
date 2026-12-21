import JQHeightCover
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
-- Q484 1637–1910.
theorem segrePivotExists (z : A.pointsOver (AlgebraicClosure K)) :
    ∃ p : Fin n × Fin n,
      z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K p.1 ∧
      (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K p.2 := by
  obtain ⟨a, ha⟩ := heightChartExists e z
  obtain ⟨b, hb⟩ := heightChartExists e (-z)
  exact ⟨(a,b), ha, hb⟩
theorem segreChartInterCover :
    (⋃ p : Fin n × Fin n,
      ({z : A.pointsOver (AlgebraicClosure K) |
        z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K p.1} ∩
       {z : A.pointsOver (AlgebraicClosure K) |
        (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K p.2})) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  obtain ⟨p, ha, hb⟩ := segrePivotExists e z
  exact Set.mem_iUnion.mpr ⟨p, ha, hb⟩
end Q484.AddChange
