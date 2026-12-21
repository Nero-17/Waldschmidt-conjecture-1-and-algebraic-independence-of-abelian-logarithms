import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [Field K] [CharZero K]

def cmFormalPrimitive (a : ℕ → K) : ℕ → K
  | 0 => 0
  | n + 1 => a n / ((n + 1 : ℕ) : K)

def cmFormalDerivative (a : ℕ → K) (n : ℕ) : K :=
  a (n + 1) * ((n + 1 : ℕ) : K)

theorem cmFormalDerivative_primitive (a : ℕ → K) :
    cmFormalDerivative (cmFormalPrimitive a) = a := by
  funext n
  exact div_mul_cancel₀ (a n) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

theorem cmFormalPrimitive_twice_coeff (a : ℕ → K) (n : ℕ) :
    cmFormalPrimitive (cmFormalPrimitive a) (n + 2) =
      a n / (((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K)) := by
  change a n / ((n + 1 : ℕ) : K) / ((n + 2 : ℕ) : K) = _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cmFormalPrimitive_twice_spec (a : ℕ → K) :
    cmFormalPrimitive (cmFormalPrimitive a) 0 = 0 ∧
    cmFormalPrimitive (cmFormalPrimitive a) 1 = 0 ∧
    cmFormalDerivative (cmFormalDerivative (cmFormalPrimitive (cmFormalPrimitive a))) = a := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [cmFormalPrimitive]
  · rw [cmFormalDerivative_primitive, cmFormalDerivative_primitive]

theorem cmFormalPrimitive_unique (a b : ℕ → K) (h0 : b 0 = 0)
    (h : cmFormalDerivative b = a) : b = cmFormalPrimitive a := by
  subst a
  funext n
  cases n with
  | zero => exact h0
  | succ n =>
    exact (mul_div_cancel_right₀ (b (n + 1))
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))).symm

theorem cmFormalPrimitive_twice_unique (a b : ℕ → K)
    (h0 : b 0 = 0) (h1 : b 1 = 0)
    (h : cmFormalDerivative (cmFormalDerivative b) = a) :
    b = cmFormalPrimitive (cmFormalPrimitive a) := by
  apply cmFormalPrimitive_unique _ _ h0
  exact cmFormalPrimitive_unique _ _ (by simp [cmFormalDerivative, h1]) h

-- X records the regular coefficients of X(q) after removing q⁻².
theorem cmSigmaLog_regular_coeff (X logSigma : ℕ → K)
    (h0 : logSigma 0 = 0) (h1 : logSigma 1 = 0)
    (h : cmFormalDerivative (cmFormalDerivative logSigma) = fun n => -X n)
    (n : ℕ) :
    logSigma (n + 2) = -X n / (((n + 1 : ℕ) : K) * ((n + 2 : ℕ) : K)) := by
  rw [cmFormalPrimitive_twice_unique _ _ h0 h1 h]
  exact cmFormalPrimitive_twice_coeff (fun i => -X i) n

end Q484.JointCrystal
