import Q484.Checker.Signatures
import Q484.JointCrystal.Modular
import Q484.JointCrystal.ModularFamily
import Q484.JointCrystal.OrbitCost
import Q484.JointCrystal.PhysicalJet
import Q484.JointCrystal.PhysicalLevel
import Q484.JointCrystal.PrimeLoss
import Q484.JointCrystal.PureSystem
import Q484.JointCrystal.Receiving
import Q484.JointCrystal.Reduction
import Q484.JointCrystal.ReductionImage
import Q484.JointCrystal.ReductionKummer
import Q484.JointCrystal.ReductionLift
import Q484.JointCrystal.ReductionPure
import Q484.JointCrystal.ResetMarks
import Q484.JointCrystal.ResidualAssembly
import Q484.JointCrystal.ResidualEntry
import Q484.JointCrystal.ResidualFixed
import Q484.JointCrystal.ResidualLift
import Q484.JointCrystal.ResidualStation
import Q484.JointCrystal.Scale
import Q484.JointCrystal.Section
import Q484.JointCrystal.SectionRow
import Q484.JointCrystal.Selection
import Q484.JointCrystal.Stability
import Q484.JointCrystal.StabilityPrimes
import Q484.Katz.CM
import Q484.Katz.Corollary
import Q484.Katz.CountEleven
import Q484.Katz.CpEleven
import Q484.Katz.Descent
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Modular
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ModularFamily
run_cmd Q484.Checker.signatures `Q484.JointCrystal.OrbitCost
run_cmd Q484.Checker.signatures `Q484.JointCrystal.PhysicalJet
run_cmd Q484.Checker.signatures `Q484.JointCrystal.PhysicalLevel
run_cmd Q484.Checker.signatures `Q484.JointCrystal.PrimeLoss
run_cmd Q484.Checker.signatures `Q484.JointCrystal.PureSystem
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Receiving
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Reduction
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ReductionImage
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ReductionKummer
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ReductionLift
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ReductionPure
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResetMarks
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResidualAssembly
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResidualEntry
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResidualFixed
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResidualLift
run_cmd Q484.Checker.signatures `Q484.JointCrystal.ResidualStation
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Scale
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Section
run_cmd Q484.Checker.signatures `Q484.JointCrystal.SectionRow
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Selection
run_cmd Q484.Checker.signatures `Q484.JointCrystal.Stability
run_cmd Q484.Checker.signatures `Q484.JointCrystal.StabilityPrimes
run_cmd Q484.Checker.signatures `Q484.Katz.CM
run_cmd Q484.Checker.signatures `Q484.Katz.Corollary
run_cmd Q484.Checker.signatures `Q484.Katz.CountEleven
run_cmd Q484.Checker.signatures `Q484.Katz.CpEleven
run_cmd Q484.Checker.signatures `Q484.Katz.Descent
