import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
namespace Q484.Perimeter
theorem u30_moments {K : Type} [Field K] (L : ℕ) (x : Fin (2 * L + 1) → K)
    (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0) (f : ℤ → K) :
    ∃ w : Fin (2 * L + 1) → K, ∀ i : ℤ, -(L : ℤ) ≤ i → i ≤ L →
      f i = ∑ j, w j * x j ^ i := by
  let A := (Matrix.vandermonde x).transpose
  let y := fun i : Fin (2 * L + 1) => f ((i.val : ℤ) - L)
  let v := (A⁻¹).mulVec y
  have hd : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have h : A.mulVec v = y := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  refine ⟨fun j => v j * x j ^ L, ?_⟩
  intro i hi hi'
  let k : Fin (2 * L + 1) := ⟨(i + L).toNat, by omega⟩
  have hk : (k.val : ℤ) = L + i := by dsimp [k]; omega
  have hy : y k = f i := by unfold y; rw [hk]; congr 1; omega
  rw [← hy, ← h]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Matrix.vandermonde x) j k * v j = v j * x j ^ L * x j ^ i
  rw [Matrix.vandermonde_apply, mul_assoc,
    ← zpow_natCast (x j) L, ← zpow_add₀ (hn j), ← hk, zpow_natCast, mul_comm]
theorem u30_vandermonde (K : Type) [Field K] [CharZero K] (B : ℕ) :
    ∃ z : Fin (2 * B + 1) → ℚ, Function.Injective z ∧ (∀ i, 0 < z i) ∧
      ∃ w : Fin (2 * B + 1) → K, ∀ j : ℤ, -(B : ℤ) ≤ j → j ≤ B →
        (if j = 0 then (1 : K) else 0) = ∑ i, w i * (z i : K) ^ j := by
  let z : Fin (2 * B + 1) → ℚ := fun i => (i.val : ℚ) + 1
  have hz : Function.Injective z := by
    intro i k h
    apply Fin.ext
    exact_mod_cast (add_right_cancel (show (i.val : ℚ) + 1 = (k.val : ℚ) + 1 from h))
  have hp : ∀ i, 0 < z i := by intro i; unfold z; positivity
  refine ⟨z, hz, hp, u30_moments B (fun i => (z i : K)) ?_ ?_ (fun j => if j = 0 then 1 else 0)⟩
  · intro i k h
    apply hz
    change (z i : K) = (z k : K) at h
    exact_mod_cast h
  · intro i
    exact_mod_cast (hp i).ne'
end Q484.Perimeter
