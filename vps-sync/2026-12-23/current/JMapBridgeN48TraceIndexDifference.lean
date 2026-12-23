import Q484.Curve.TraceRankDifferenceN7
import Q484.Curve.LocalEllipticRank
import Q484.Curve.SchemeTraceDifference
import Q484.Curve.KernelPointSplit

namespace Q484.Curve
open Module Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
set_option maxHeartbeats 2200000

local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

variable [DecidableEq DescentField] [DecidableEq Ω] [DecidableEq DescentCompletion]
  [DecidableEq ℚ_[2]] [Module.Finite ℤ G]

/- N48: instantiate A,e,he with the trace kernel and its fixed five coordinates
   as in n48KernelIndexDifference below. Supply finite generation of G from
   global descent and E,ec,eg,e₅,e₁ from the local elliptic model. The last
   rank equality is for this A, the one needed for the N47Witness point. -/
theorem n48TraceIndexDifference (A : AbelianVariety ℚ)
    (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints)
    (he : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
        (e (σ • x)).val (absoluteFive σ j))
    (E : AbelianVariety ℚ) (ec : E.parameters (Fin 1)) (eg : E.goodParameters ec)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C) :
    finrank ℤ G = finrank ℤ B + 2 ∧
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 ∧
    finrank ℤ G = finrank ℤ B + finrank ℤ A.points ∧
    finrank ℤ G - finrank ℤ B = finrank ℤ A.points ∧
    finrank ℤ A.points = 2 := by
  letI : Module.Finite ℤ B := rationalPointFiniteOfDescentN7
  obtain ⟨⟨l,il,fl⟩,⟨c,ic,fc⟩⟩ := localEllipticLattices E ec eg e₅ e₁
  obtain ⟨gap,ker⟩ := index_trace_rank l il fl c ic fc
  have sum := schemeTraceRankDifference A e he
  exact ⟨gap,ker,sum,by omega,(schemeTraceRankTwoIff A e he).mpr gap⟩

/- At the N48 call site replace W,E,f,P,iso,hover,s,t,tr,split by the
   restriction-of-scalars model, its trace and the base-change comparisons.
   The local data must concern that same E. No rank input is used. -/
theorem n48KernelIndexDifference
    (W E : AbelianVariety ℚ) (f : W.variety ⟶ E.variety) [IsMonHom f]
    (P : AbelianVariety Ω)
    (iso : pullback (schemeKernel f).hom (fieldSpecMap ℚ Ω) ≅ P.variety.left)
    (hover : iso.hom ≫ P.variety.hom = pullback.snd _ _)
    (s : W.pointsOver Ω ≃+ (Fin 5 → GeoPoints)) (t : E.pointsOver Ω ≃+ GeoPoints)
    (tr : ∀ y : W.pointsOver Ω, t (mapFieldPoints f y) = ∑ j, s y j)
    (split : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (y : W.pointsOver Ω) (j : Fin 5),
      descentPointMap σ.toRingEquiv.toRingHom (s y j) = s (σ • y) (absoluteFive σ j))
    (ec : E.parameters (Fin 1)) (eg : E.goodParameters ec)
    (e₅ : E.pointsOver DescentCompletion ≃+ L) (e₁ : E.pointsOver ℚ_[2] ≃+ C) :
    let A := kernelVariety W E f P iso hover
    finrank ℤ G = finrank ℤ B + 2 ∧
    pointKernelRank (X := G) (Y := B) globalPointTrace = 2 ∧
    finrank ℤ G = finrank ℤ B + finrank ℤ A.points ∧
    finrank ℤ G - finrank ℤ B = finrank ℤ A.points ∧
    finrank ℤ A.points = 2 :=
  n48TraceIndexDifference (kernelVariety W E f P iso hover)
    (kernelPointSplit W E f P iso hover s t tr)
    (kernelPointSplit_galois W E f P iso hover s t tr split) E ec eg e₅ e₁

#print axioms n48TraceIndexDifference
#print axioms n48KernelIndexDifference
end
end Q484.Curve
