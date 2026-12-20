import Q484.JointCrystal.CurvePureIndex
import Q484.JointCrystal.CurveTateContinuous

namespace Q484.Height
open Q484.JointCrystal

theorem curveBetti_open_of_index {K L : Type} [Field K] [Field L] [Algebra K L]
    [DecidableEq L] [Algebra L ℂ] [Algebra.IsAlgebraic K L] [IsGalois K L]
    {W : WeierstrassCurve.Affine K} (d : CurveBetti W L)
    (hi : d.tate.range.FiniteIndex) : IsOpen (Set.range d.tate) :=
  compactFiniteIndexOpen d.tate d.tate_continuous hi

end Q484.Height
