import Q484.HeightFull.VectorOpenInverseComplex
import Q484.AddChange.Pivot
import Q484.HeightFull.VectorComplex
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddGraph Q484.AddChange Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K)

theorem vectorPlanePivotMem (y : A.pointsOver ℂ) (i : Fin 3)
    (hi : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i) (k : Fin 3) :
    pivotRatios e i y hi k ≠ 0 ↔ y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k := by
  unfold pivotRatios
  rw [chartEval (X := A.variety) (L := ℂ) e i y.toMul hi k]
  exact affineCoord_ne (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi k

theorem vectorPlaneCover (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (L : PeriodPair) (kernel : ∀ z ∈ L.lattice, l z = 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    {X Y : ℂ → ℂ} (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (coord : ∀ z ∉ L.lattice, ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (l z) h = ![X z,Y z / 2,1]) :
    ((e ⁻¹ᵁ U K 2) ⊔ (e ⁻¹ᵁ U K 1) = ⊤) ∧
    ∀ k : Fin 3, ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate 0 0 k) := by
  constructor
  · apply top_unique
    apply vectorOpenComplexLE A
    intro y _
    obtain ⟨z,rfl⟩ := surj y
    by_cases hz : z ∈ L.lattice
    · rw [kernel z hz,← map_zero l]
      exact Or.inr h₀
    exact Or.inl (coord z hz).choose
  apply vectorOpenInverseComplex A
  intro y k
  obtain ⟨z,rfl⟩ := surj y
  by_cases hz : z ∈ L.lattice
  · rw [kernel z hz,neg_zero]
    exact id
  obtain ⟨h,hc⟩ := coord z hz
  obtain ⟨hn,hcn⟩ := coord (-z) (by simpa using hz)
  rw [← map_neg,← vectorPlanePivotMem e _ 2 h k,← vectorPlanePivotMem e _ 2 hn k,
    hc,hcn,evenX z hz,oddY z hz]
  fin_cases k <;> simp [neg_div]

#print axioms vectorPlaneCover
end Q484.HeightFull
