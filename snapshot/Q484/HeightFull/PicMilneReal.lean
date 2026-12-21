import Q484.HeightFull.PicIdealMilnePrincipal
import Q484.HeightFull.RankMilneRealReduction
import Q484.HeightFull.RankMilneLatticeConjugate

namespace Q484.HeightFull
open Q484.JointCrystal

/-- Milne, Elliptic Curves, first edition, I.4.18–19, III.3.3,
III.3.6–11 and V.7.1. The lattice is attached to the curve equipped
with dX/Y. On the short model the affine ordinate is Y/2. -/
theorem picMilneReal
    (principal : PicIdealPrincipalExtension)
    (scalar : RankMilneScalarSource picMilneTranslatedRegular)
    (lattice : entry75LatticeExistence)
    (unif : entry75ShortUniformization)
    (unique : RankMilneLatticeUnique) :
    RankMilneRealUniformization :=
  rankMilneRealReduction picMilneTranslatedRegular
    (picIdealMilneRegular (picIdealMilneExtension principal)) scalar
    ⟨lattice, unif⟩ unique rankMilneLatticeConjugate

#print axioms picMilneReal
end Q484.HeightFull
