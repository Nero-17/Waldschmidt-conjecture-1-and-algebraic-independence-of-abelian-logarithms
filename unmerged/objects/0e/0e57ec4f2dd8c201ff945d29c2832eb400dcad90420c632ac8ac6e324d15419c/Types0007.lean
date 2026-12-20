import Q484.Checker.Signatures
import Q484.Criterion.ScaledPowerSample
import Q484.Criterion.ScaledSampleCost
import Q484.Criterion.SectionSpan
import Q484.Criterion.SelectCorrected
import Q484.Criterion.SelectSample
import Q484.Criterion.SelectedCRT
import Q484.Criterion.SelectedGrid
import Q484.Criterion.SelectedJets
import Q484.Criterion.SelectedSection
import Q484.Criterion.SelectedTrace
import Q484.Criterion.Shear
import Q484.Criterion.ShiftLattice
import Q484.Criterion.ShiftLift
import Q484.Criterion.SpectralPower
import Q484.Criterion.SpectralSum
import Q484.Criterion.SplitModulus
import Q484.Criterion.StableCriterion
import Q484.Criterion.Stopping
import Q484.Criterion.StreamApprox
import Q484.Criterion.StreamReal
import Q484.Criterion.StreamTrace
import Q484.Criterion.TowerGain
import Q484.Criterion.TowerSample
import Q484.Criterion.TraceATG
import Q484.Criterion.TraceApprox
import Q484.Criterion.TraceData
import Q484.Criterion.TraceSelection
import Q484.Criterion.TraceSum
import Q484.Criterion.TraceTransport
import Q484.Criterion.Truncation
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledPowerSample
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledSampleCost
run_cmd Q484.Checker.signatures `Q484.Criterion.SectionSpan
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectCorrected
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectSample
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedCRT
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedJets
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedSection
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.Shear
run_cmd Q484.Checker.signatures `Q484.Criterion.ShiftLattice
run_cmd Q484.Checker.signatures `Q484.Criterion.ShiftLift
run_cmd Q484.Checker.signatures `Q484.Criterion.SpectralPower
run_cmd Q484.Checker.signatures `Q484.Criterion.SpectralSum
run_cmd Q484.Checker.signatures `Q484.Criterion.SplitModulus
run_cmd Q484.Checker.signatures `Q484.Criterion.StableCriterion
run_cmd Q484.Checker.signatures `Q484.Criterion.Stopping
run_cmd Q484.Checker.signatures `Q484.Criterion.StreamApprox
run_cmd Q484.Checker.signatures `Q484.Criterion.StreamReal
run_cmd Q484.Checker.signatures `Q484.Criterion.StreamTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.TowerGain
run_cmd Q484.Checker.signatures `Q484.Criterion.TowerSample
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceATG
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceApprox
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceData
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceSelection
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceSum
run_cmd Q484.Checker.signatures `Q484.Criterion.TraceTransport
run_cmd Q484.Checker.signatures `Q484.Criterion.Truncation
