import Q484.Checker.Tools
import Q484.SingleCrystal.ChainEventualInput
import Q484.SingleCrystal.ChainGeometricLoci
import Q484.SingleCrystal.ChainLocalInput
import Q484.SingleCrystal.ChainOtherShift
import Q484.SingleCrystal.ChainPoleSelection
import Q484.SingleCrystal.ChainProjectionTest
import Q484.SingleCrystal.ChainPullLoci
import Q484.SingleCrystal.TransportPowerKillGraph
import Q484.SingleCrystal.TransportPowerKillHom
import Q484.Unnumbered.EqualSide
import Q484.Unnumbered.JacAll
import Q484.Unnumbered.JacTransAffine
import Q484.Unnumbered.SixVandermonde
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainEventualInput
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainGeometricLoci
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainLocalInput
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainOtherShift
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainPoleSelection
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainProjectionTest
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainPullLoci
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.TransportPowerKillGraph
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.TransportPowerKillHom
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.EqualSide
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.JacAll
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.JacTransAffine
run_cmd Q484.Checker.auditModule `Q484.Unnumbered.SixVandermonde
