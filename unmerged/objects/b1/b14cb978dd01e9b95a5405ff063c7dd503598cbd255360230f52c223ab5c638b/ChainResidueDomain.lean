import Q484.SingleCrystal.ChainResidueCoord
namespace Q484.Height.FW
open MeasureTheory Set
noncomputable section
def residueDomain (P : Periods) (a b : ℝ) : Set ℂ :=
  (residueCoord P) ⁻¹' (Ioo a (a+1) ×ˢ Ioo b (b+1))

end
end Q484.Height.FW
