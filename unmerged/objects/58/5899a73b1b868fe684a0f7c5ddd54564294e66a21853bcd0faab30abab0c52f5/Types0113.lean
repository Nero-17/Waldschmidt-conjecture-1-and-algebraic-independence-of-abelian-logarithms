import Q484.Checker.Signatures
import Q484.Readout.AllPlaceJets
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
import Q484.Readout.CDShear
import Q484.Readout.CDWindow
import Q484.Readout.CharacterJet
import Q484.Readout.ChartBad
import Q484.Readout.ChartCost
import Q484.Readout.ChartDenExists
import Q484.Readout.ChartExpansion
import Q484.Readout.ChartFamily
import Q484.Readout.ChartFamilyDyadic
import Q484.Readout.ChartGridDen
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Readout.AllPlaceJets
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
run_cmd Q484.Checker.signatures `Q484.Readout.CDShear
run_cmd Q484.Checker.signatures `Q484.Readout.CDWindow
run_cmd Q484.Checker.signatures `Q484.Readout.CharacterJet
run_cmd Q484.Checker.signatures `Q484.Readout.ChartBad
run_cmd Q484.Checker.signatures `Q484.Readout.ChartCost
run_cmd Q484.Checker.signatures `Q484.Readout.ChartDenExists
run_cmd Q484.Checker.signatures `Q484.Readout.ChartExpansion
run_cmd Q484.Checker.signatures `Q484.Readout.ChartFamily
run_cmd Q484.Checker.signatures `Q484.Readout.ChartFamilyDyadic
run_cmd Q484.Checker.signatures `Q484.Readout.ChartGridDen
