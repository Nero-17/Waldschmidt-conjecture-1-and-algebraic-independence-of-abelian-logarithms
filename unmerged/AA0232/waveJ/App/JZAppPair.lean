import JZAppInverse
import JZAppNode
namespace Q484.Tensor
open Q484.Stopping Q484.JVAppMatrix
open scoped Classical

theorem rect_same_block_two_sided25 {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j) :
    ∃ e : Fin s.card ≃ ↥s,
    let z := fun i => latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) (e i).val
    let B := (N : ℝ) * ∑ t : Fin 3 × Fin 3, ‖sepZ τ b t.1 t.2‖
    (V z)⁻¹ * V z = 1 ∧ V z * (V z)⁻¹ = 1 ∧
    ∀ x : Fin s.card → ℂ,
      (∑ i, ‖((V z).mulVec x) i‖ ^ 2 ≤
        ((s.card : ℝ) * max 1 B ^ (s.card - 1)) ^ 2 * ∑ i, ‖x i‖ ^ 2) ∧
      (∑ i, ‖(((V z)⁻¹).mulVec x) i‖ ^ 2 ≤
        ((s.card : ℝ) * (((s.card - 1).factorial : ℝ) *
          ((1 + B) / (((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im|)) ^ (s.card - 1))) ^ 2 *
          ∑ i, ‖x i‖ ^ 2) := by
  obtain ⟨e, h⟩ := jzAppInverse hm H τ b hb s block (fun i _ => jzAppNode τ b i)
  refine ⟨e, ?_⟩
  intro z B
  obtain ⟨hl, hr, _, hi⟩ := h
  exact ⟨hl, hr, fun x =>
    ⟨forward_mulVec_euclidean (z := z) (fun i => jzAppNode τ b (e i).val) x, hi x⟩⟩
end Q484.Tensor
