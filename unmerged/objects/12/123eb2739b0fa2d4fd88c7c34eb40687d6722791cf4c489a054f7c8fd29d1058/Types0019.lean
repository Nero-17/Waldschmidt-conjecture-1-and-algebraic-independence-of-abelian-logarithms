import Q484.Checker.Signatures
import Q484.Criterion.RelabelTrace
import Q484.Criterion.Rounding
import Q484.Criterion.SampleDenominator
import Q484.Criterion.SampleLifts
import Q484.Criterion.SampledArithmeticGrid
import Q484.Criterion.ScalarObstruction
import Q484.Criterion.ScaledCover
import Q484.Criterion.ScaledPowerSample
import Q484.Criterion.ScaledPowerSampleBound
import Q484.Criterion.ScaledSampleCost
import Q484.Criterion.ScaledSampleCostBound
import Q484.Criterion.SectionSpan
import Q484.Criterion.SelectCorrected
import Q484.Criterion.SelectSample
import Q484.Criterion.SelectSampleBound
import Q484.Criterion.SelectedCRT
import Q484.Criterion.SelectedGrid
import Q484.Criterion.SelectedJets
import Q484.Criterion.SelectedSection
import Q484.Criterion.SelectedTrace
import Q484.Criterion.SharedJet
import Q484.Criterion.SharedMaskedJet
import Q484.Criterion.SharedPhysicalJet
import Q484.Criterion.Shear
import Q484.Criterion.ShiftLattice
import Q484.Criterion.ShiftLift
import Q484.Criterion.ShiftedMass
import Q484.Criterion.SingleEmbedding
import Q484.Criterion.SlicePosition
import Q484.Criterion.SpectralPower
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Criterion.RelabelTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.Rounding
run_cmd Q484.Checker.signatures `Q484.Criterion.SampleDenominator
run_cmd Q484.Checker.signatures `Q484.Criterion.SampleLifts
run_cmd Q484.Checker.signatures `Q484.Criterion.SampledArithmeticGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.ScalarObstruction
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledCover
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledPowerSample
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledPowerSampleBound
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledSampleCost
run_cmd Q484.Checker.signatures `Q484.Criterion.ScaledSampleCostBound
run_cmd Q484.Checker.signatures `Q484.Criterion.SectionSpan
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectCorrected
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectSample
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectSampleBound
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedCRT
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedGrid
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedJets
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedSection
run_cmd Q484.Checker.signatures `Q484.Criterion.SelectedTrace
run_cmd Q484.Checker.signatures `Q484.Criterion.SharedJet
run_cmd Q484.Checker.signatures `Q484.Criterion.SharedMaskedJet
run_cmd Q484.Checker.signatures `Q484.Criterion.SharedPhysicalJet
run_cmd Q484.Checker.signatures `Q484.Criterion.Shear
run_cmd Q484.Checker.signatures `Q484.Criterion.ShiftLattice
run_cmd Q484.Checker.signatures `Q484.Criterion.ShiftLift
run_cmd Q484.Checker.signatures `Q484.Criterion.ShiftedMass
run_cmd Q484.Checker.signatures `Q484.Criterion.SingleEmbedding
run_cmd Q484.Checker.signatures `Q484.Criterion.SlicePosition
run_cmd Q484.Checker.signatures `Q484.Criterion.SpectralPower
