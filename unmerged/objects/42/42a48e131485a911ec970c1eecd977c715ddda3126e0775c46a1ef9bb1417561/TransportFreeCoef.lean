import Mathlib
namespace Q484.CrystalFull
open DividedPowerAlgebra
set_option Elab.async false

variable {U : Type*} [CommRing U]
local notation "D" => DividedPowerAlgebra U U

noncomputable def evalCoef (δ : Derivation U D D) (ev₀ : D →ₐ[U] U) (n : ℕ) : D →ₗ[U] U :=
  ev₀.toLinearMap.comp (δ.toLinearMap ^ n)

theorem evalCoef_dp (δ : Derivation U D D) (ev₀ : D →ₐ[U] U)
    (hd : ∀ n : ℕ, δ (dp U (n+1) (1 : U)) = dp U n (1 : U))
    (he : ∀ n : ℕ, ev₀ (dp U (n+1) (1 : U)) = 0)
    (n m : ℕ) : evalCoef δ ev₀ n (dp U m (1 : U)) = if m=n then 1 else 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [evalCoef,dp_zero]
    | succ m => simpa [evalCoef] using he m
  | succ n ih =>
    have step (x : D) : evalCoef δ ev₀ (n+1) x = evalCoef δ ev₀ n (δ x) := by
      unfold evalCoef
      rw [pow_succ]
      rfl
    rw [step]
    cases m with
    | zero => simp [dp_zero]
    | succ m => simp only [hd,ih,Nat.succ.injEq]

#print axioms evalCoef_dp
end Q484.CrystalFull
