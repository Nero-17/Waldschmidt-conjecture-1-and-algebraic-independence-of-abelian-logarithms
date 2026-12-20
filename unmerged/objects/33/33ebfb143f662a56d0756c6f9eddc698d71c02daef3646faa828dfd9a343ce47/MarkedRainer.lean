import Q484.HeightComplex.MarkedSimpleResidue
import Q484.HeightComplex.MarkedRainerCore
namespace Q484.Height.FW
abbrev RainerTotal (P : Periods) : Prop := RainerTotalCore res P
abbrev RainerCircle : Prop := RainerCircleCore res
theorem torusResidues_of_rainer {P : Periods} (ht : RainerTotal P) (hc : RainerCircle) :
    TorusResidues P := torusResidues_of_rainerCore markedSimpleResidue ht hc
#print axioms torusResidues_of_rainer
end Q484.Height.FW
