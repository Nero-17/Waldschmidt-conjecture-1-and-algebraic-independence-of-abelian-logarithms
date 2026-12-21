import JKHeightSegre
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K))

theorem heightChartExists :
    ∃ a : Fin n,
      z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a := by
  have h : e (z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K))) ∈
      (⨆ i : Fin n, U K i) := by
    rw [Q484.Projection.ProjectiveChart.cover (Fin n) K]
    exact Set.mem_univ _
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨a, ha⟩

/-- Q484 lines 1637–1910. Select both pivots before descending to the same field. -/
theorem segreChartFieldExists :
    ∃ (a b : Fin n)
      (ha : z.toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
      (hb : (-z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
      (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (w : Fin n × Fin n → T), w (a,b) = 1 ∧
      (∀ i, T.val (w (i,b)) = pivotRatios e a z ha i) ∧
      (∀ j, T.val (w (a,j)) = pivotRatios e b (-z) hb j) ∧
      (∀ i j, w (i,j) = w (i,b) * w (a,j)) := by
  obtain ⟨a, ha⟩ := heightChartExists e z
  obtain ⟨b, hb⟩ := heightChartExists e (-z)
  exact ⟨a, b, ha, hb, segreChartField e z a b ha hb⟩
end Q484.AddChange
