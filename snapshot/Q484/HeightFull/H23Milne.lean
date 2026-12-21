import Q484.HeightFull.RankMilneRealReduction
import Q484.HeightFull.RankMilneLatticeConjugate

namespace Q484.HeightFull
open Q484.JointCrystal

theorem h23Milne
    (Regular : (E : WeierstrassCurve.Affine ℂ) → (E.Point → E.Point) → Prop)
    (regular : ∀ (W : WeierstrassCurve ℂ) [W.IsElliptic], RankMilneRegularCurve W (Regular W.toAffine))
    (scalar : RankMilneScalarSource Regular)
    (lattice : entry75LatticeExistence)
    (cover : entry75ShortUniformization)
    (unique : RankMilneLatticeUnique) :
    RankMilneRealUniformization :=
  rankMilneRealReduction Regular regular scalar ⟨lattice, cover⟩ unique
    rankMilneLatticeConjugate

#print axioms h23Milne
end Q484.HeightFull
