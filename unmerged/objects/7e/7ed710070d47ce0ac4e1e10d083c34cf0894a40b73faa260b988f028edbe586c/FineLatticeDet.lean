import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Q484.HeightFull.RankFineRestrictionSpan

namespace Q484.Height

theorem fineLatticeDet {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]
    (S : Submodule ℤ_[p] (J → ℤ_[p])) (a : ℕ)
    (full : ∀ x : J → ℤ_[p], (p : ℤ_[p]) ^ a • x ∈ S)
    (b : Module.Basis J ℤ_[p] S) (C : Matrix J J ℤ)
    (hc : ∀ i j, (C i j : ℤ_[p]) = (b j).val i) : C.det ≠ 0 := by
  classical
  let x : J → S := fun j => ⟨(p : ℤ_[p]) ^ a • Pi.single j 1, full _⟩
  let U := Matrix.of fun i j => b.repr (x j) i
  have he : (Int.castRingHom ℤ_[p]).mapMatrix C * U =
      (p : ℤ_[p]) ^ a • (1 : Matrix J J ℤ_[p]) := by
    ext i j
    have h := congrArg (fun z : S => z.val i) (b.sum_repr (x j))
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h
    change (∑ k, (C i k : ℤ_[p]) * b.repr (x j) k) = _
    simp_rw [hc]
    conv_lhs => arg 2; ext k; rw [mul_comm]
    rw [h]
    simp [x, Pi.single_apply, Matrix.one_apply, eq_comm]
  intro hz
  have hd := congrArg Matrix.det he
  rw [Matrix.det_mul, ← RingHom.map_det, hz, map_zero, zero_mul,
    Matrix.det_smul, Matrix.det_one, mul_one] at hd
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact (pow_ne_zero _ (pow_ne_zero a hp)) hd.symm

#print axioms fineLatticeDet
end Q484.Height

