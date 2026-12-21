import JWAppBlock
import JVAppMatrix

namespace Q484.Tensor
open Q484.Stopping Q484.JVAppMatrix
open scoped Classical

theorem jyAppBlockInverse {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ i ∈ s, ∀ j ∈ s, latticePair (rectSubgroup hm H) i =
      latticePair (rectSubgroup hm H) j) :
    ∃ e : Fin s.card ≃ ↥s,
    let z := fun i => latticeNode (fun t : Fin 3 × Fin 3 => sepZ τ b t.1 t.2) (e i).val
    (∀ i j, i ≠ j →
      ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| ≤ ‖z i - z j‖) ∧
    ∃ P : Fin s.card → Polynomial ℂ,
      (∀ i, (P i).natDegree < s.card) ∧
      (∀ i j, (P i).eval (z j) = if i = j then 1 else 0) ∧
      U P * V z = 1 ∧ V z * U P = 1 ∧ (V z)⁻¹ = U P := by
  obtain ⟨e, h⟩ := jwAppBlock hm H τ b hb s block
  refine ⟨e, ?_⟩
  intro z
  obtain ⟨hsep, P, hP⟩ := h
  have hd : ∀ i, (P i).natDegree < s.card := fun i => (hP i).1
  have he : ∀ i j, (P i).eval (z j) = if i = j then 1 else 0 := by
    intro i j
    have hj : (P i).eval (z j) = if j = i then 1 else 0 := (hP i).2.1 j
    rw [hj]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  obtain ⟨hl, hr⟩ := inverse_pair z P hd he
  exact ⟨hsep, P, hd, he, hl, hr, Matrix.inv_eq_left_inv hl⟩

end Q484.Tensor
