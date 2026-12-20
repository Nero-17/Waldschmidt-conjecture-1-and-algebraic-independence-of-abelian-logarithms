import Q484.Checker.Tools
import Q484.SingleCrystal.ChainTowerPlaces
import Q484.SingleCrystal.ChainVariableCharacterLetters
import Q484.SingleCrystal.ChainVariableChosen
import Q484.SingleCrystal.ChainVariableEventual
import Q484.SingleCrystal.ChainVariableInput
import Q484.SingleCrystal.ChainVariableLocal
import Q484.SingleCrystal.ChainVariableOther
import Q484.SingleCrystal.ChainVariableRows
import Q484.SingleCrystal.ChainVariableTests
set_option maxHeartbeats 0
set_option maxRecDepth 16384
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainTowerPlaces
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableCharacterLetters
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableChosen
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableEventual
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableInput
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableLocal
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableOther
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableRows
run_cmd Q484.Checker.auditModule `Q484.SingleCrystal.ChainVariableTests
