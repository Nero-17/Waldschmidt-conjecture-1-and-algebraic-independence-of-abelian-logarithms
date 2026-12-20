import Q484.HeightComplex.RankArchAffGiven
import Q484.HeightFull.GridPhysicalValues
import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.AddGraph Q484.Curve Q484.Main Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem rankArchGeneratedScaleBase (W : WeierstrassCurve.Affine K) (P : W.Point) :
    gridParameter W (weierstrassBasePoint W F P) =
      algebraMap K F (-2 * markedX P / markedY P) := by
  rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat]
  cases P with
  | zero => simp only [markedX,markedY,map_zero]; rfl
  | some x y h => rw [markedY,map_mul,map_ofNat]; rfl

theorem rankArchGeneratedScale [NumberField K] [Algebra K ℂ] [CharZero F]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (inj₀ : Function.Injective φ₀)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1])
    (φ : A.pointsOver F ≃+ ((markedShort g₂ g₃).baseChange F).Point)
    (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
    (b : A.points) :
    -2 * markedX (φ (A.extend F b)) / markedY (φ (A.extend F b)) =
      algebraMap K F (-2 * markedX (φ₀ b) / markedY (φ₀ b)) := by
  have h : φ (A.extend F b) = weierstrassBasePoint (markedShort g₂ g₃) F (φ₀ b) :=
    rankArchAffGiven e g₂ g₃ φ₀ inj₀ compat₀ φ compat b
  rw [← rankArchGeneratedScaleBase (F:=F),← h,gridParameter]
  cases φ (A.extend F b) <;> rfl

#print axioms rankArchGeneratedScale
end Q484.HeightFull
