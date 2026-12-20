import Q484.Checker.Signatures
import Q484.Rank.WaldschmidtParameters
import Q484.Rank.WaldschmidtPolar
import Q484.Rank.WaldschmidtPosition
import Q484.Rank.WaldschmidtRegular
import Q484.Rank.WaldschmidtTangent
import Q484.Rank.ZeroChart
import Q484.Readout.AbsoluteChart
import Q484.Readout.ActualGrid
import Q484.Readout.ActualLevel
import Q484.Readout.ActualPeriod
import Q484.Readout.AffineAction
import Q484.Readout.AnalyticExpansion
import Q484.Readout.AnalyticGridChart
import Q484.Readout.AnalyticRows
import Q484.Readout.Assembly
import Q484.Readout.Basis
import Q484.Readout.Bost
import Q484.Readout.BostGrid
import Q484.Readout.CDDense
import Q484.Readout.CDDenseValues
import Q484.Readout.CDEndos
import Q484.Readout.CDEventual
import Q484.Readout.CDGlobal
import Q484.Readout.CDInclude
import Q484.Readout.CDKernel
import Q484.Readout.CDLevels
import Q484.Readout.CDOrdered
import Q484.Readout.CDProject
import Q484.Readout.CDReduce
import Q484.Readout.CDSeparated
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Rank.WaldschmidtParameters
run_cmd Q484.Checker.signatures `Q484.Rank.WaldschmidtPolar
run_cmd Q484.Checker.signatures `Q484.Rank.WaldschmidtPosition
run_cmd Q484.Checker.signatures `Q484.Rank.WaldschmidtRegular
run_cmd Q484.Checker.signatures `Q484.Rank.WaldschmidtTangent
run_cmd Q484.Checker.signatures `Q484.Rank.ZeroChart
run_cmd Q484.Checker.signatures `Q484.Readout.AbsoluteChart
run_cmd Q484.Checker.signatures `Q484.Readout.ActualGrid
run_cmd Q484.Checker.signatures `Q484.Readout.ActualLevel
run_cmd Q484.Checker.signatures `Q484.Readout.ActualPeriod
run_cmd Q484.Checker.signatures `Q484.Readout.AffineAction
run_cmd Q484.Checker.signatures `Q484.Readout.AnalyticExpansion
run_cmd Q484.Checker.signatures `Q484.Readout.AnalyticGridChart
run_cmd Q484.Checker.signatures `Q484.Readout.AnalyticRows
run_cmd Q484.Checker.signatures `Q484.Readout.Assembly
run_cmd Q484.Checker.signatures `Q484.Readout.Basis
run_cmd Q484.Checker.signatures `Q484.Readout.Bost
run_cmd Q484.Checker.signatures `Q484.Readout.BostGrid
run_cmd Q484.Checker.signatures `Q484.Readout.CDDense
run_cmd Q484.Checker.signatures `Q484.Readout.CDDenseValues
run_cmd Q484.Checker.signatures `Q484.Readout.CDEndos
run_cmd Q484.Checker.signatures `Q484.Readout.CDEventual
run_cmd Q484.Checker.signatures `Q484.Readout.CDGlobal
run_cmd Q484.Checker.signatures `Q484.Readout.CDInclude
run_cmd Q484.Checker.signatures `Q484.Readout.CDKernel
run_cmd Q484.Checker.signatures `Q484.Readout.CDLevels
run_cmd Q484.Checker.signatures `Q484.Readout.CDOrdered
run_cmd Q484.Checker.signatures `Q484.Readout.CDProject
run_cmd Q484.Checker.signatures `Q484.Readout.CDReduce
run_cmd Q484.Checker.signatures `Q484.Readout.CDSeparated
