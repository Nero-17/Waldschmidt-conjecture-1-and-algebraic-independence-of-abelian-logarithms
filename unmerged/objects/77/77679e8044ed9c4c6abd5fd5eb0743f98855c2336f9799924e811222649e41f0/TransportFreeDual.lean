import Q484.CrystalFull.TransportFreeCoef
import Q484.CrystalFull.TransportFreeEval
namespace Q484.CrystalFull
open DividedPowerAlgebra
set_option Elab.async false
variable {U : Type*} [CommRing U] {I : Ideal U} (d : DividedPowers I)
local notation "D" => DividedPowerAlgebra U U

theorem freeEval_zero_succ (n : ℕ) :
    freeEval d 0 I.zero_mem (dp U (n+1) (1 : U)) = 0 := by
  rw [freeEval_dp,d.dpow_eval_zero (Nat.succ_ne_zero n)]

theorem freeDual_dp (δ : Derivation U D D)
    (hd : ∀ n : ℕ, δ (dp U (n+1) (1 : U)) = dp U n (1 : U)) (n m : ℕ) :
    evalCoef δ (freeEval d 0 I.zero_mem) n (dp U m (1 : U)) = if m=n then 1 else 0 :=
  evalCoef_dp δ _ hd (freeEval_zero_succ d) n m

#print axioms freeEval_zero_succ
#print axioms freeDual_dp
end Q484.CrystalFull
