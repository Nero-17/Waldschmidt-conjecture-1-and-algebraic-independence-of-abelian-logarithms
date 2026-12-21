import JYAppBlockInverse
import JXAppForward

namespace Q484.Tensor
open Q484.Stopping Q484.JVAppMatrix
open scoped Classical

variable {N m : ℕ} [NeZero N] [NeZero m]

theorem jzAppNode (τ b : ℂ) (f : Multiplicative ((Fin 3 × Fin 3) → ZMod N)) :
    ‖latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) f‖ ≤
      (N : ℝ) * ∑ t : Fin 3 × Fin 3, ‖sepZ τ b t.1 t.2‖ := by
  simp only [latticeNode, integralForm_apply]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro t _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [latticeLift, Int.cast_natCast, Complex.norm_natCast]
  exact_mod_cast (f.toAdd t).val_lt.le

theorem jzAppForwardInverse (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j) :
    ∃ e : Fin s.card ≃ ↥s,
    let z := fun i => latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) (e i).val
    ∃ P : Fin s.card → Polynomial ℂ,
      U P * V z = 1 ∧ V z * U P = 1 ∧ (V z)⁻¹ = U P ∧
      ∀ x : Fin s.card → ℂ, ∑ r, ‖((V z).mulVec x) r‖ ^ 2 ≤
        ((s.card : ℝ) * max 1 ((N : ℝ) * ∑ t : Fin 3 × Fin 3, ‖sepZ τ b t.1 t.2‖) ^
          (s.card - 1)) ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
  obtain ⟨e, h⟩ := jyAppBlockInverse hm H τ b hb s block
  refine ⟨e, ?_⟩
  intro z
  obtain ⟨_, P, _, _, hl, hr, he⟩ := h
  exact ⟨P, hl, hr, he, forward_mulVec_euclidean (z := z)
    (fun i => jzAppNode τ b (e i).val)⟩

end Q484.Tensor
