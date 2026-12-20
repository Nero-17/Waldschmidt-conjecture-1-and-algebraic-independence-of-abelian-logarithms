import Q484.HeightFull.GridPhysicalValues
import Q484.HeightFull.MarkedCurvePoints
import Q484.AddChange.Pivot

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {K L I : Type} [Field K] [Field L] [Algebra K L] [CharZero L]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K)
    (W : WeierstrassCurve.Affine K) {J : I → Type}
local notation "Pt" => Point (W.baseChange L)

theorem vectorGridX (m N : ℕ) (Q : I → Pt) (P : ∀ i, J i → Pt) (B : I → L)
    (c : ∀ i, J i → L) (Y : I → A.pointsOver L) (good : ∀ i, Q i ≠ 0)
    (compat : ∀ i x y h, Q i = .some x y h →
      ∃ hy : (Y i).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (Y i) hy = ![x,y,1]) :
    let a := gridPhysical W m N Q P B c
    ∃ hy : ∀ i, (Y i).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2,
      (∀ i, pivotRatios e 2 (Y i) (hy i) 0 = a.W i) ∧
      (∀ i, pivotRatios e 2 (Y i) (hy i) 1 = a.W' i / 2) ∧
      (∀ i, pivotRatios e 2 (Y i) (hy i) = ![a.W i,a.W' i / 2,1]) := by
  intro a
  have H (i : I) : ∃ hy : (Y i).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2,
      pivotRatios e 2 (Y i) hy = ![gridAffineX W (Q i),gridAffineY W (Q i) / 2,1] := by
    cases hq : Q i with
    | zero => exact (good i hq).elim
    | some x y h =>
      obtain ⟨hy,he⟩ := compat i x y h hq
      refine ⟨hy,?_⟩
      rw [he,gridAffineX,gridAffineY,mul_div_cancel_left₀ _ (by norm_num : (2:L) ≠ 0)]
  choose hy h using H
  exact ⟨hy,fun i => congrFun (h i) 0,fun i => congrFun (h i) 1,h⟩

theorem vectorGridShort (g₂ g₃ : K) :
    (markedShort g₂ g₃).baseChange L =
      markedShort (algebraMap K L g₂) (algebraMap K L g₃) := by
  simp [markedShort, WeierstrassCurve.baseChange, WeierstrassCurve.map,map_ofNat]

#print axioms vectorGridX
#print axioms vectorGridShort
end Q484.HeightFull
