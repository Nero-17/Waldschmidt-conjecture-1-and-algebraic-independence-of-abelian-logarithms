import Q484.HeightFull.RankStopSectionRowImages
import Q484.HeightFull.RankStopWaveField
import Q484.Height.ComplexEmbedding
import Q484.Height.WeierstrassAction
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.HeightFull
open Q484.Signed.Direct Q484.Height.ComplexFactor Q484.Crystal Q484.Upper Q484.Division NumberField
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
variable {I K L : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L]
local instance toriImagesLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype


open WeierstrassCurve.Affine
theorem rankStopToriRowImages
    [Algebra L ℂ] [IsScalarTower K L ℂ] [DecidableEq K] [DecidableEq L]
    (D : WeierstrassCurve.Affine K) (points : I → D.Point) (free : LinearIndependent ℤ points)
    (lg : D.Point → ℂ) (S Y : ℂ → ℂ)
    (exp : ℂ →+ ((D.baseChange L).baseChange ℂ).Point)
    (X : ℂ → ℂ)
    (aff : ∀ z, S z ≠ 0 → ∃ h, exp z = Point.some (X z) (Y z/2) h)
    (zero : ∀ z, S z = 0 ↔ exp z = 0)
    (logL : (D.baseChange L).Point → ℂ)
    (law : ∀ a, exp (logL a) = complexPointEmbedding D L a)
    (lg₁ : ∀ a, logL (weierstrassBasePoint D L a) = lg a)
    (chart : EllipticChart (Labels (upperMarks (I:=I)))) (hY : chart.Y = Y)
    (hq : ∀ i (j : upperMarks i), chart.q (.inl i) j = lg (points j.val))
    (hI : ∃ i : K, i^2 = -1) :
    ∃ imag : K, algebraMap K ℂ imag = Complex.I ∧
      ∀ (F : Type) [Field F] [Algebra K F] (τ : F →ₐ[K] ℂ),
      τ (algebraMap K F imag) = Complex.I ∧
      ∀ i j, τ (algebraMap K F (markedY (points (windowUpperLabels I ⟨i,j⟩).val.2))) =
        chart.Y (chart.q i j) := by
  obtain ⟨a,ha⟩ := hI
  obtain ⟨imag,hi⟩ := rankStopWaveI a ha
  refine ⟨imag,hi,?_⟩
  intro F _ _ τ
  refine ⟨(τ.commutes _).trans hi,?_⟩
  rintro (i|i) j
  · rw [τ.commutes, hY]
    refine Eq.trans ?_ (congrArg Y (hq i j).symm)
    change algebraMap K ℂ (markedY (points j.val)) = Y (lg (points j.val))
    have hx := law (weierstrassBasePoint D L (points j.val))
    rw [lg₁] at hx
    have ne := free.ne_zero j.val
    cases he : points j.val with
    | zero => exact (ne he).elim
    | some x y h =>
      rw [he] at hx
      change exp _ = Point.some (algebraMap L ℂ (algebraMap K L x)) (algebraMap L ℂ (algebraMap K L y)) _ at hx
      have nz : S (lg (.some x y h)) ≠ 0 := by
        intro hz
        have bad := (zero _).mp hz
        rw [hx] at bad
        cases bad
      obtain ⟨hh,ea⟩ := aff _ nz
      have eq := hx.symm.trans ea
      have ey := congrArg (fun P => affineCoords ((D.baseChange L).baseChange ℂ) P true) eq
      change algebraMap L ℂ (algebraMap K L y) = Y (lg (.some x y h))/2 at ey
      change algebraMap K ℂ (2*y) = _
      rw [map_mul,map_ofNat,← IsScalarTower.algebraMap_apply K L ℂ,ey]
      ring
  · exact Empty.elim j
#print axioms rankStopToriRowImages
end Q484.Height
