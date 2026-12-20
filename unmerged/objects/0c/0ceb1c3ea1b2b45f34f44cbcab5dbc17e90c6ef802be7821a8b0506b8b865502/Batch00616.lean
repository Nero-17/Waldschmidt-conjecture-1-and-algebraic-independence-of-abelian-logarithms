import Q484.Checker.Tools
import Q484.JointCrystal.ManyNodeWindow
import Q484.JointCrystal.ManyNormalize
import Q484.JointCrystal.ManyPrecision
import Q484.JointCrystal.ManyRationalAudit
import Q484.JointCrystal.ManyRationalRead
import Q484.JointCrystal.ManyRationalWindow
import Q484.JointCrystal.ManyRealCost
import Q484.JointCrystal.ManyRealCostUnramified
import Q484.JointCrystal.ManySelect
import Q484.JointCrystal.ManyStageStart
import Q484.JointCrystal.ManyUniformMove
import Q484.JointCrystal.ManyWindowMove
import Q484.MixedFull.JointAnyLift
import Q484.MixedFull.JointFinal
import Q484.MixedFull.JointFinalAll
import Q484.MixedFull.MarkedArchEventually
import Q484.MixedFull.MarkedSampleEventually
import Q484.MixedFull.PolyGridJets
import Q484.MixedFull.PolyGridMarkedJets
import Q484.MixedFull.PolyGridMeasured
import Q484.MixedFull.PresentedGeometry
import Q484.MixedFull.PresentedLayerArithmetic
import Q484.MixedFull.TowerArchPower
import Q484.MixedFull.TowerArchPowerMixed
import Q484.MixedFull.TowerArithmeticBare
import Q484.MixedFull.TowerArithmeticEventually
import Q484.MixedFull.TowerArithmeticGeometry
import Q484.MixedFull.TowerArithmeticGood
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyNodeWindow
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyNormalize
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyPrecision
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyRationalAudit
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyRationalRead
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyRationalWindow
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyRealCost
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyRealCostUnramified
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManySelect
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyStageStart
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyUniformMove
run_cmd Q484.Checker.auditModule `Q484.JointCrystal.ManyWindowMove
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointAnyLift
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointFinal
run_cmd Q484.Checker.auditModule `Q484.MixedFull.JointFinalAll
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedArchEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.MarkedSampleEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.PolyGridJets
run_cmd Q484.Checker.auditModule `Q484.MixedFull.PolyGridMarkedJets
run_cmd Q484.Checker.auditModule `Q484.MixedFull.PolyGridMeasured
run_cmd Q484.Checker.auditModule `Q484.MixedFull.PresentedGeometry
run_cmd Q484.Checker.auditModule `Q484.MixedFull.PresentedLayerArithmetic
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArchPower
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArchPowerMixed
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticBare
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticEventually
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticGeometry
run_cmd Q484.Checker.auditModule `Q484.MixedFull.TowerArithmeticGood
