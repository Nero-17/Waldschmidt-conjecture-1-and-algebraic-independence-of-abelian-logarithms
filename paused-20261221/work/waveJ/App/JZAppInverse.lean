import JYAppBlockInverse
import JXAppInverse
import JWAppNorm

namespace Q484.Tensor
open Q484.Stopping Q484.JVAppMatrix
open scoped Classical

theorem jzAppInverse {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j)
    {B : ℝ} (hz : ∀ i ∈ s, ‖latticeNode
      (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) i‖ ≤ B) :
    ∃ e : Fin s.card ≃ ↥s,
    let z := fun i => latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) (e i).val
    (V z)⁻¹ * V z = 1 ∧ V z * (V z)⁻¹ = 1 ∧
    (∀ i r, ‖(V z)⁻¹ i r‖ ≤ ((s.card - 1).factorial : ℝ) *
      ((1 + B) / (((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im|)) ^ (s.card - 1)) ∧
    ∀ x : Fin s.card → ℂ, ∑ i, ‖(((V z)⁻¹).mulVec x) i‖ ^ 2 ≤
      ((s.card : ℝ) * (((s.card - 1).factorial : ℝ) *
        ((1 + B) / (((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im|)) ^ (s.card - 1))) ^ 2 *
          ∑ j, ‖x j‖ ^ 2 := by
  obtain ⟨e, h⟩ := jyAppBlockInverse hm H τ b hb s block
  refine ⟨e, ?_⟩
  intro z
  obtain ⟨hsep, P, _, _, hl, hr, hinv⟩ := h
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := by
    intro he
    exact hb (by simp [he])
  have hp : 0 < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hq) (norm_pos_iff.mpr hn))
      (lt_min zero_lt_one (abs_pos.mpr hb))
  have heq : (V z)⁻¹ = U P := hinv
  refine ⟨by rw [heq]; exact hl, by rw [heq]; exact hr, ?_⟩
  have hentry := inverse_entry_uniform (z := z) hp hsep (fun i => hz (e i).val (e i).property)
  exact ⟨hentry, fun x => jwMatrixEuclidean (V z)⁻¹ x hentry⟩

end Q484.Tensor
