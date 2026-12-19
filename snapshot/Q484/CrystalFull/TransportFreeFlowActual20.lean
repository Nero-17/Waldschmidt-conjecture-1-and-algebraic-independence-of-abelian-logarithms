import Q484.CrystalFull.TransportFreePrimitive20
import Q484.CrystalFull.TransportFreeFlow20
namespace Q484.CrystalFull
open DividedPowerAlgebra
variable {U : Type*} [CommRing U] {I : Ideal U}

noncomputable def freePDFlow (d : DividedPowers I) : FreePDFlow U (DividedPowerAlgebra U U) where
  ε := freeEval d 0 I.zero_mem
  δ := (transportFreeDerivative U).choose
  primitive := freePrimitiveExistsUnique d

theorem freePDFlow_dp (d : DividedPowers I) (n : ℕ) :
    (freePDFlow d).γ d n (dp U 1 (1:U)) = dp U n (1:U) := by
  have hd (m : ℕ) : (freePDFlow d).δ (dp U (m+1) (1:U)) = dp U m (1:U) :=
    (transportFreeDerivative U).choose_spec m
  have he (m : ℕ) : (freePDFlow d).ε (dp U (m+1) (1:U)) = 0 :=
    freeEval_zero_succ d m
  have hx : (freePDFlow d).ε (dp U 1 (1:U)) ∈ I := (he 0).symm ▸ I.zero_mem
  induction n with
  | zero => rw [FreePDFlow.γ_zero, dp_zero]
  | succ m ih =>
    apply (freePDFlow d).ext_value
    · rw [(freePDFlow d).γ_const d hx, he 0, he m, d.dpow_eval_zero (Nat.succ_ne_zero m)]
    · rw [(freePDFlow d).γ_deriv d m, ih, hd 0, hd m, dp_zero, mul_one]

theorem freePDFlow_const (d : DividedPowers I) {x : U} (hx : x ∈ I) (n : ℕ) :
    (freePDFlow d).γ d n (algebraMap U (DividedPowerAlgebra U U) x) =
      algebraMap U (DividedPowerAlgebra U U) (d.dpow n x) := by
  have he (a : U) : (freePDFlow d).ε (algebraMap U (DividedPowerAlgebra U U) a) = a :=
    (freePDFlow d).ε.commutes a
  have hm : (freePDFlow d).ε (algebraMap U (DividedPowerAlgebra U U) x) ∈ I := by
    rw [he]
    exact hx
  apply (freePDFlow d).ext_value
  · rw [(freePDFlow d).γ_const d hm, he, he]
  · cases n with
    | zero => rw [FreePDFlow.γ_zero, d.dpow_zero hx, map_one (algebraMap U (DividedPowerAlgebra U U))]
    | succ m =>
      rw [(freePDFlow d).γ_deriv d m, Derivation.map_algebraMap, mul_zero,
        Derivation.map_algebraMap]

#print axioms freePDFlow_dp
#print axioms freePDFlow_const
end Q484.CrystalFull
