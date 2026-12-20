import Q484.Checker.Signatures
import Q484.Tubes.Slice
import Q484.Tubes.Split
import Q484.Tubes.Strip
import Q484.Tubes.Uniform
import Q484.Upper.Actual
import Q484.Upper.ActualError
import Q484.Upper.ActualLoss
import Q484.Upper.ActualPrecision
import Q484.Upper.Assemble
import Q484.Upper.AssembleActual
import Q484.Upper.AssembleCompressed
import Q484.Upper.AssembleGrid
import Q484.Upper.AssembleLetters
import Q484.Upper.AssemblePaper
import Q484.Upper.AssemblePhysical
import Q484.Upper.AssembleScalar
import Q484.Upper.AssembleSelection
import Q484.Upper.AssembleSigned
import Q484.Upper.AssembleWhole
import Q484.Upper.AssembleWholePhysical
import Q484.Upper.AssignedData
import Q484.Upper.BlockEnvelope
import Q484.Upper.Budget
import Q484.Upper.Chain
import Q484.Upper.ChainData
import Q484.Upper.CorrectedChain
import Q484.Upper.Count
import Q484.Upper.Data
import Q484.Upper.DigitEnvelope
import Q484.Upper.DigitRank
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Tubes.Slice
run_cmd Q484.Checker.signatures `Q484.Tubes.Split
run_cmd Q484.Checker.signatures `Q484.Tubes.Strip
run_cmd Q484.Checker.signatures `Q484.Tubes.Uniform
run_cmd Q484.Checker.signatures `Q484.Upper.Actual
run_cmd Q484.Checker.signatures `Q484.Upper.ActualError
run_cmd Q484.Checker.signatures `Q484.Upper.ActualLoss
run_cmd Q484.Checker.signatures `Q484.Upper.ActualPrecision
run_cmd Q484.Checker.signatures `Q484.Upper.Assemble
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleActual
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleCompressed
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleGrid
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleLetters
run_cmd Q484.Checker.signatures `Q484.Upper.AssemblePaper
run_cmd Q484.Checker.signatures `Q484.Upper.AssemblePhysical
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleScalar
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleSelection
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleSigned
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleWhole
run_cmd Q484.Checker.signatures `Q484.Upper.AssembleWholePhysical
run_cmd Q484.Checker.signatures `Q484.Upper.AssignedData
run_cmd Q484.Checker.signatures `Q484.Upper.BlockEnvelope
run_cmd Q484.Checker.signatures `Q484.Upper.Budget
run_cmd Q484.Checker.signatures `Q484.Upper.Chain
run_cmd Q484.Checker.signatures `Q484.Upper.ChainData
run_cmd Q484.Checker.signatures `Q484.Upper.CorrectedChain
run_cmd Q484.Checker.signatures `Q484.Upper.Count
run_cmd Q484.Checker.signatures `Q484.Upper.Data
run_cmd Q484.Checker.signatures `Q484.Upper.DigitEnvelope
run_cmd Q484.Checker.signatures `Q484.Upper.DigitRank
