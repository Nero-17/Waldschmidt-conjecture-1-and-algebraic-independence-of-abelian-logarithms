import Q484.Checker.Signatures
import Q484.Compression.Inverse
import Q484.Compression.JetBlock
import Q484.Compression.JetBounds
import Q484.Compression.JetCanonical
import Q484.Compression.JetChain
import Q484.Compression.JetCost
import Q484.Compression.JetExp
import Q484.Compression.JetGrid
import Q484.Compression.JetMode
import Q484.Compression.JetRectangle
import Q484.Compression.KronBasis
import Q484.Compression.KronRank
import Q484.Compression.LagrangeBounds
import Q484.Compression.LagrangeInverse
import Q484.Compression.LayerCount
import Q484.Compression.LinearBounds
import Q484.Compression.LocalPhase
import Q484.Compression.LocalRank
import Q484.Compression.LocalShift
import Q484.Compression.LogBounds
import Q484.Compression.MarkedBlock
import Q484.Compression.MarkedBoundary
import Q484.Compression.MarkedGrid
import Q484.Compression.MarkedPhase
import Q484.Compression.MarkedRank
import Q484.Compression.ModeBlocks
import Q484.Compression.ModeChain
import Q484.Compression.ModeCost
import Q484.Compression.ModeGrid
import Q484.Compression.ModeNorm
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.deepTerms true
set_option maxRecDepth 16384
set_option pp.maxSteps 10000000
run_cmd Q484.Checker.signatures `Q484.Compression.Inverse
run_cmd Q484.Checker.signatures `Q484.Compression.JetBlock
run_cmd Q484.Checker.signatures `Q484.Compression.JetBounds
run_cmd Q484.Checker.signatures `Q484.Compression.JetCanonical
run_cmd Q484.Checker.signatures `Q484.Compression.JetChain
run_cmd Q484.Checker.signatures `Q484.Compression.JetCost
run_cmd Q484.Checker.signatures `Q484.Compression.JetExp
run_cmd Q484.Checker.signatures `Q484.Compression.JetGrid
run_cmd Q484.Checker.signatures `Q484.Compression.JetMode
run_cmd Q484.Checker.signatures `Q484.Compression.JetRectangle
run_cmd Q484.Checker.signatures `Q484.Compression.KronBasis
run_cmd Q484.Checker.signatures `Q484.Compression.KronRank
run_cmd Q484.Checker.signatures `Q484.Compression.LagrangeBounds
run_cmd Q484.Checker.signatures `Q484.Compression.LagrangeInverse
run_cmd Q484.Checker.signatures `Q484.Compression.LayerCount
run_cmd Q484.Checker.signatures `Q484.Compression.LinearBounds
run_cmd Q484.Checker.signatures `Q484.Compression.LocalPhase
run_cmd Q484.Checker.signatures `Q484.Compression.LocalRank
run_cmd Q484.Checker.signatures `Q484.Compression.LocalShift
run_cmd Q484.Checker.signatures `Q484.Compression.LogBounds
run_cmd Q484.Checker.signatures `Q484.Compression.MarkedBlock
run_cmd Q484.Checker.signatures `Q484.Compression.MarkedBoundary
run_cmd Q484.Checker.signatures `Q484.Compression.MarkedGrid
run_cmd Q484.Checker.signatures `Q484.Compression.MarkedPhase
run_cmd Q484.Checker.signatures `Q484.Compression.MarkedRank
run_cmd Q484.Checker.signatures `Q484.Compression.ModeBlocks
run_cmd Q484.Checker.signatures `Q484.Compression.ModeChain
run_cmd Q484.Checker.signatures `Q484.Compression.ModeCost
run_cmd Q484.Checker.signatures `Q484.Compression.ModeGrid
run_cmd Q484.Checker.signatures `Q484.Compression.ModeNorm
