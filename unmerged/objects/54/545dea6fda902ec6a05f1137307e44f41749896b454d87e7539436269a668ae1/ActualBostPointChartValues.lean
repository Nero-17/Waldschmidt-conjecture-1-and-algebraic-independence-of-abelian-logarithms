import Q484.HeightFull.ActualBostPointChartOverlap
import Q484.HeightFull.ActualOriginCoordinatePivot

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
local notation "O₀" => (e ⁻¹ᵁ U K 2)
local notation "O₁" => (e ⁻¹ᵁ U K 1)
local notation "V" => (actionPolarOpen e b)
local notation "I₀" => (O₀ ⊓ V : A.variety.left.Opens)
local notation "R₀" => (vectorOpenLE A (actionPolarLe e b)).left.appTop

theorem actualBostPointChartValues
    (l : (I₀).toScheme ⟶ (O₀).toScheme) (r : (I₀).toScheme ⟶ (V).toScheme)
    (hl : l ≫ (O₀).ι = (I₀).ι) (hr : r ≫ (V).ι = (I₀).ι)
    (S X Y : ℂ → ℂ) (u : ℂ → A.pointsOver ℂ)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀)
    (coord : ∀ z hz, pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1]) :
    ∀ z, S z ≠ 0 → Y z ≠ 0 →
      let s := -2 * X z / Y z
      let t := -2 / Y z
      1-0*s*t-algebraMap K ℂ b*t^2 ≠ 0 →
      ∃ (p : Spec (.of ℂ) ⟶ (I₀).toScheme) (_hp : p ≫ (I₀).ι ≫ A.variety.hom = fieldSpecMap K ℂ),
        ∃ (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O₀),
        (p ≫ l) ≫ (O₀).ι = y.toMul.left ∧
        pivotRatios e 2 y hy = ![X z,Y z / 2,1] ∧
        picGeoComplexRing ((p ≫ r).appTop (R₀ (-(O₁).topIso.inv (hyperplaneEq e 1 0)))) = s ∧
        picGeoComplexRing ((p ≫ r).appTop (R₀ (-(O₁).topIso.inv (hyperplaneEq e 1 2)))) = t ∧
        picGeoComplexRing ((p ≫ r).appTop (R₀ (actionPolarDen e b))) = 1-0*s*t-algebraMap K ℂ b*t^2 ∧
        picGeoComplexRing (p.appTop (r.appTop (actionPolarParam e b))) = s := by
  intro z hz hn s t hd
  simp only [zero_mul,sub_zero] at hd
  obtain ⟨p,py,h⟩ := actualBostPointChartOverlap e b (u z) (mem z hz) (X z) (Y z) (coord z hz) hn hd
  have hp : p ≫ (I₀).ι ≫ A.variety.hom = fieldSpecMap K ℂ := by
    rw [← Category.assoc, py]
    exact Over.w (u z).toMul
  refine ⟨p,hp,u z,mem z hz,?_,coord z hz,?_⟩
  · rw [Category.assoc, hl, py]
  have er : r = (vectorOpenLE A (show I₀ ≤ V from inf_le_right)).left := by
    apply (cancel_mono (V).ι).mp
    exact hr.trans (Scheme.homOfLE_ι _ (show I₀ ≤ V from inf_le_right)).symm
  dsimp only at h
  rw [er,← actualOriginRatioEq e 0,← actualOriginRatioEq e 2,zero_mul,zero_mul,sub_zero]
  exact ⟨h.1,h.2.1,h.2.2,h.1⟩

#print axioms actualBostPointChartValues
end Q484.HeightFull


