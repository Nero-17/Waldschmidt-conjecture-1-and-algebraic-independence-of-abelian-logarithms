import Q484.Checker.Tools
import Q484.ZeroReceive.Presented
import Q484.ZeroReceive.Receivers
import Q484.ZeroTower.Arch
import Q484.ZeroTower.EventualLayerArithmeticAlpha
import Q484.ZeroTower.Finite
import Q484.ZeroTower.Geometry
import Q484.ZeroTower.Points
import Q484.ZeroTower.Recv
import Q484.ZeroTower.Regular
import Q484.ZeroTower.RegularPlaces
import Q484.ZeroTower.RegularProduct
import Q484.ZeroTower.Sample
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Presented
run_cmd Q484.Checker.auditModule `Q484.ZeroReceive.Receivers
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Arch
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.EventualLayerArithmeticAlpha
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Finite
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Geometry
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Points
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Recv
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Regular
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.RegularPlaces
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.RegularProduct
run_cmd Q484.Checker.auditModule `Q484.ZeroTower.Sample
