import JUHeightDehom

open MvPolynomial
namespace Q484.Projection.ProjectiveChart
noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem juRatioLeft : Function.LeftInverse (juDehom K i) (jtChartMap K i) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [jtChartMap, eval₂Hom_C, RingHom.comp_apply, juDehom_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, hp, jtChartMap_X, juDehom_ratio]

theorem juRatioSurjective
    (hgen : Subring.closure
      (Set.range ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp (constants ι K)) ∪
        Set.range (jtRatio K i)) = ⊤) :
    Function.Surjective (jtChartMap K i) := by
  have h : (⊤ : Subring (chartRing K i)) ≤ (jtChartMap K i).range := by
    rw [← hgen, Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨C c, by rw [jtChartMap, eval₂Hom_C]⟩
    · exact ⟨X j, jtChartMap_X K i j⟩
  intro x
  exact h (Subring.mem_top x)

theorem juRatioRight
    (hgen : Subring.closure
      (Set.range ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp (constants ι K)) ∪
        Set.range (jtRatio K i)) = ⊤) :
    Function.RightInverse (juDehom K i) (jtChartMap K i) := by
  intro x
  obtain ⟨p, rfl⟩ := juRatioSurjective K i hgen x
  exact congrArg (jtChartMap K i) (juRatioLeft K i p)

end
end Q484.Projection.ProjectiveChart
