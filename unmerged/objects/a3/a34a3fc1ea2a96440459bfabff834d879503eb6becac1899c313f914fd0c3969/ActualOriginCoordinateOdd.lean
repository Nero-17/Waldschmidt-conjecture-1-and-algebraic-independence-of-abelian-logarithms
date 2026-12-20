import Q484.HeightFull.ActualOriginCoordinateSupply
import Q484.HeightFull.ActualVectorAtlasGroupOdd
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Main Q484.Local Q484.Crystal
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "N" => ((𝟙 A.variety)⁻¹).left

theorem actualPivotOdd (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (L : PeriodPair) (kernel : ∀ z ∈ L.lattice, l z = 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    {X Y : ℂ → ℂ} (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (coord : ∀ z ∉ L.lattice, ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (l z) h = ![X z,Y z / 2,1])
    (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) :
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j := by
  obtain ⟨z,rfl⟩ := surj y
  by_cases hz : z ∈ L.lattice
  · revert hy
    rw [kernel z hz,neg_zero,← map_zero l]
    intro hy
    refine ⟨hy,?_⟩
    intro j hj
    rw [p₀]
    fin_cases j <;> simp at hj ⊢
  obtain ⟨h,hc⟩ := coord z hz
  obtain ⟨h',hc'⟩ := coord (-z) (by simpa using hz)
  rw [← map_neg]
  have hn : (l (-z)).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := by
    rw [← vectorPlanePivotMem e _ 2 h' 1,hc',oddY z hz]
    rw [← vectorPlanePivotMem e _ 2 h 1,hc] at hy
    simpa using hy
  refine ⟨hn,?_⟩
  intro j hj
  have mul (x : A.pointsOver ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (hx' : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O) :
      pivotRatios e 2 x hx 1 * pivotRatios e 1 x hx' j = pivotRatios e 2 x hx j := by
    unfold pivotRatios
    rw [Q484.AddGraph.chartEval e 2 x.toMul hx,Q484.AddGraph.chartEval e 1 x.toMul hx',Q484.AddGraph.chartEval e 2 x.toMul hx]
    exact (affineCoord_mul (x.toMul.left ≫ e) 2 1 hx hx' j).symm
  apply mul_left_cancel₀ ((vectorPlanePivotMem e _ 2 h' 1).mpr hn)
  rw [mul _ h' hn, mul_neg, hc',evenX z hz,oddY z hz]
  have hm := mul _ h hy
  rw [hc] at hm
  fin_cases j
  · simpa [neg_div] using hm.symm
  · exact False.elim (hj rfl)
  · simpa [neg_div] using hm.symm

#print axioms actualPivotOdd




end Q484.HeightFull
