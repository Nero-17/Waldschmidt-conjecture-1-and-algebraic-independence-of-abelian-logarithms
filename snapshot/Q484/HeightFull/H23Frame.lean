import Q484.HeightFull.N7ActualSigmaGeometric

namespace Q484.Height
open Q484.HeightGrid Q484.JointCrystal
open NumberField IsLocalRing CategoryTheory.Limits Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry Q484.HeightFull Q484.Geometry
open Q484.AddChange Q484.Projection.ProjectiveChart Q484.Readout
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

theorem h23FrameAxis {K L : Type} [Field K] [NumberField K] [Field L]
    [Algebra K L] [Algebra L ℂ]
    {S : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S]
    (incl : schemeTorus K Unit ⟶ S)
    (frame : fieldRows S L → ℂ)
    (origin : frame 0 = 1)
    (translate : ∀ m : Additive Lˣ, ∀ y : fieldRows S L,
      frame (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl) + y) =
        algebraMap L ℂ (m.toMul : L) * frame y) :
    ∀ m : Additive Lˣ,
      frame (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl)) =
        algebraMap L ℂ (m.toMul : L) := by
  intro m
  simpa only [add_zero, origin, mul_one] using translate m 0

#print axioms h23FrameAxis
end Q484.Height
