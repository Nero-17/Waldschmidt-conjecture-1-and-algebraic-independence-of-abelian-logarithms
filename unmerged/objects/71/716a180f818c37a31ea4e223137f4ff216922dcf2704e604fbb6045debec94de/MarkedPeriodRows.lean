import Q484.Readout.JetOrbit
import Q484.Mixed.Period
import Q484.Main.Orbit
import Q484.FourierCut.GridPhysical

namespace Q484.Mixed
open Q484.Readout Q484.Main Q484.FourierCut Matrix
open scoped Classical
set_option maxHeartbeats 1800000
variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T] {d : ℕ}
local notation "τ" => (2*Real.pi*Complex.I : ℂ)
local notation "A" => I ⊕ T

theorem markedPeriodRows (U : Matrix A A ℂ) (z : A → ℂ)
    (hU : ∀ (x : A → ℂ) (r : T), (U *ᵥ x) (.inr r) = x (.inr r))
    (j : Letter A) :
    let M := periodDiagonal τ U * jetMatrix z
    M (.inl ()) j = τ * (if j = .inl () then 1 else 0) ∧
    ∀ r : T, M (.inr (.inl (.inr r))) j =
      (if j = .inr (.inl (.inr r)) then 1 else 0) -
      (if j = .inl () then z (.inr r) else 0) := by
  intro M
  let x : Letter A → ℂ := Pi.single j 1
  let p := (blockColumns (K := ℂ) (ι := A)).symm x
  have hx : blockColumns p = x := LinearEquiv.apply_symm_apply _ _
  have hm : M *ᵥ x = blockColumns (τ*p.1, U *ᵥ (p.2.1 - p.1 • z), fun k => U *ᵥ p.2.2 k) := by
    rw [← hx]
    unfold M jetMatrix
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    change periodDiagonal τ U *ᵥ coordinateShear (-z) (blockColumns p) = _
    rw [← blockColumns_jetShear]
    exact periodDiagonal_apply _ _ _ _ _
  have hv (i : Letter A) : (M *ᵥ x) i = M i j := by
    simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
  constructor
  · rw [← hv,hm]
    change τ * x (.inl ()) = _
    simp [x,Pi.single_apply, eq_comm]
  · intro r
    rw [← hv,hm]
    change (U *ᵥ (p.2.1 - p.1 • z)) (.inr r) = _
    rw [hU]
    change x (.inr (.inl (.inr r))) - x (.inl ()) * z (.inr r) = _
    simp [x,Pi.single_apply, eq_comm, ite_mul]

theorem mixedPeriodRow (Ψ : Matrix I I ℂ) (x : A → ℂ) (r : T) :
    ((τ • period Ψ τ⁻¹) *ᵥ x) (.inr r) = x (.inr r) := by
  rw [period_U _ _ (by exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)]
  simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
#print axioms markedPeriodRows
end Q484.Mixed
