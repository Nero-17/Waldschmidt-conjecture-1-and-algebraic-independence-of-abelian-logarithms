import Q484.Local.EnvelopeIdeal
import Q484.Smooth.StationDen
import Q484.SignedFull.MarkedFamilyShift
import Q484.MixedFull.RightGrid

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local Q484.Mixed NumberField MvPolynomial
variable {F V : Type} [Field F] [NumberField F]

def gridIdealClear (D : Ideal (𝓞 F)) (p : MvPolynomial V F) : Prop :=
  ∀ m, IdealClears D (p.coeff m)

end Q484.HeightGrid
