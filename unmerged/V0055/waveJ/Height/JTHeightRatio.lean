import Q484.Projection.ProjectiveChart

open AlgebraicGeometry MvPolynomial

namespace Q484.Projection.ProjectiveChart
noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {ι : Type} (K : Type) [Field K] (i : ι)

def jtRatio (j : {j : ι // j ≠ i}) : chartRing K i :=
  HomogeneousLocalization.mk
    ⟨1, ⟨X j.val, degree_X K j.val⟩, ⟨X i, degree_X K i⟩,
      ⟨1, pow_one _⟩⟩

def jtChartMap : MvPolynomial {j : ι // j ≠ i} K →+* chartRing K i :=
  eval₂Hom ((algebraMap ↥(grading ι K 0) (chartRing K i)).comp
    (constants ι K)) (jtRatio K i)

@[simp] theorem jtChartMap_X (j : {j : ι // j ≠ i}) :
    jtChartMap K i (X j) = jtRatio K i j := by
  simp [jtChartMap]

def jtSectionMap :
    MvPolynomial {j : ι // j ≠ i} K →+* Γ(space ι K, U K i) :=
  (sectionEquiv K i).toRingHom.comp (jtChartMap K i)

theorem jtRatioSection_mem_range (j : {j : ι // j ≠ i}) :
    sectionEquiv K i (jtRatio K i j) ∈ Set.range (jtSectionMap K i) := by
  refine ⟨X j, ?_⟩
  change sectionEquiv K i (jtChartMap K i (X j)) = _
  rw [jtChartMap_X]

def jtPointMap (x : ι → K) : MvPolynomial {j : ι // j ≠ i} K →+* K :=
  eval (fun j : {j : ι // j ≠ i} => x j.val / x i)

theorem jtPivot (x : ι → K) (hi : x i ≠ 0) : x i / x i = 1 :=
  div_self hi

theorem jtChangeChart (x : ι → K) (k : ι) (hi : x i ≠ 0) (hk : x k ≠ 0)
    (j : ι) (hji : j ≠ i) (hjk : j ≠ k) (hki : k ≠ i) :
    jtPointMap K k x (X ⟨j, hjk⟩) * jtPointMap K i x (X ⟨k, hki⟩) =
      jtPointMap K i x (X ⟨j, hji⟩) := by
  simp only [jtPointMap, eval_X]
  field_simp

end
end Q484.Projection.ProjectiveChart
