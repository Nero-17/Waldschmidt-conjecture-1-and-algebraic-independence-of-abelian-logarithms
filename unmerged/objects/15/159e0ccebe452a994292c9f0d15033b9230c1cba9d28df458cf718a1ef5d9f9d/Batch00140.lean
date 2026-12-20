import Q484.Checker.Tools
import Q484.SingleCrystal.ChainSelectDlmf
import Q484.SingleCrystal.ChainSelectLabelY
import Q484.SingleCrystal.ChainSelectMarkedChart
import Q484.SingleCrystal.ChainSelectMarkedTower
import Q484.SingleCrystal.ChainSelectModelTower
import Q484.SingleCrystal.ChainSelectMultiples
import Q484.SingleCrystal.ChainSelectRightChart
import Q484.SingleCrystal.ChainSelectTower
import Q484.SingleCrystal.StreamDirectionGridSmall
import Q484.Unnumbered.CommonLayer
import Q484.Unnumbered.RectNormGrowth
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectDlmf
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectLabelY
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectMarkedChart
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectMarkedTower
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectModelTower
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectMultiples
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectRightChart
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainSelectTower
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.StreamDirectionGridSmall
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.CommonLayer
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.RectNormGrowth
