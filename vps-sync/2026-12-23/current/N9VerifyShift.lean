import JH19ActualShiftRepair

/- Q484-acshift-H19-ShiftRepair. Batch 220149 receipt 57–63.
Source 5900503ee9d988479bc5401a3ebb901b21110fa74fb722181352617371597768
Object da2b0bc878f56ccffeaf845a8a827b7af7570823a0046e1beef002c26e7cc978
The three recorded reviews by acshift, acshift/gridjoin and root returned this
conditional interface. The 29 receipt-backed source/object pairs reachable
from AuditH19Shift matched. The nine external Q484 imports require the frozen
base environment. No credit for Actual, selection, rows or N9F19.
Lines 106–110 retain one threshold before N and one shift for both bounds.
Recheck both constants and their transitive axioms on the receiving path. -/
#check @Q484.Main.gridSelection.fixedActualH19ShiftRepair
#check @Q484.Main.gridSelection.fixedActualH19ShiftRows
#print axioms Q484.Main.gridSelection.fixedActualH19ShiftRepair
#print axioms Q484.Main.gridSelection.fixedActualH19ShiftRows
