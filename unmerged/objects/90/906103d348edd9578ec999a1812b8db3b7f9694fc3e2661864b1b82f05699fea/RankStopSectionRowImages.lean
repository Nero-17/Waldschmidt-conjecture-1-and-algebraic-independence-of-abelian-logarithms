import Q484.HeightFull.RankStopSectionSingle
import Q484.HeightFull.RankStopSectionFW
import Q484.HeightFull.RankStopActualField
import Q484.HeightComplex.MarkedChartPackage

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph Q484.Local
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.HeightFull
open Q484.Signed.Direct Q484.Height.ComplexFactor Q484.Crystal Q484.Upper Q484.Division NumberField
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
variable {I K L : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [Algebra K L]
local instance sectionImagesLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype

theorem rankStopSectionRowImages
    (D : WeierstrassCurve.Affine ℤ) (hD : D.Δ ≠ 0)
    (P : I → (D.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (m : ℕ) (hm : 0 < m)
    (imag : K) (himag : algebraMap K ℂ imag = Complex.I)
    (τK : L →ₐ[K] ℂ) (F : IntermediateField K L) [FiniteDimensional K F]
    (E₀ : EllipticChart (Labels (upperMarks (I:=I))))
    (hg : algebraMap K ℂ (algebraMap ℚ K ((D.c₄ : ℚ)/12)) = E₀.g₂)
    (hy : ∀ (i : I) (j : upperMarks i), algebraMap K ℂ
      (markedY (rankFrameImage D hD K (m • P j.val))) = E₀.Y (E₀.q (.inl i) j)) :
    letI : NumberField F := towerNumberField K F
    let τ₀ := (τK.comp F.val).restrictScalars ℚ
    let t := algebraMap ℚ K ∘ rankStopSectionY D (fun i => m • P i)
    τ₀ (algebraMap K F imag) = Complex.I ∧
    τ₀ (algebraMap K F (algebraMap ℚ K ((D.c₄ : ℚ)/12))) = E₀.g₂ ∧
    ∀ i j, τ₀ (algebraMap K F (t (windowUpperLabels I ⟨i,j⟩).val.2)) = E₀.Y (E₀.q i j) := by
  intro _ τ₀ t
  have comm (x : K) : τ₀ (algebraMap K F x) = algebraMap K ℂ x := (τK.comp F.val).commutes x
  refine ⟨(comm _).trans himag,(comm _).trans hg,?_⟩
  rintro (i|i) j
  · refine (comm _).trans (Eq.trans ?_ (hy i j))
    rw [rankFrameImage_Y D hD K _ ((rankMultipleFree free m hm).ne_zero j.val)]
    rfl
  · exact Empty.elim j

#print axioms rankStopSectionRowImages
end Q484.Height
