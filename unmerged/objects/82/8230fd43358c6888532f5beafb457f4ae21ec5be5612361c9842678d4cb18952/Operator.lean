import Q484.Smooth.GridJointSize
import Q484.Tensor.SliceMatrix

namespace Q484.OnePlaceFull
open Q484.Smooth Q484.Tensor
open scoped NumberField

/-- Global arithmetic bounds at every node, before restricting the local tests
to a selected family of embeddings. The index type may include both the
receiving prime and the grid point. -/
theorem movingAllNodeOperator {F X Y V P : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n : ℕ}
    (shift : P → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : P → V → F) (out : Matrix Y X F) (input : Matrix X Y F)
    (D : Ideal (𝓞 F)) (E : P → Ideal (𝓞 F))
    (hD : D ≠ ⊥) (hE : ∀ p, E p ≠ ⊥)
    (ho : ∀ i j, IdealClears D (out i j))
    (hi : ∀ i j, IdealClears D (input i j))
    (hs : ∀ p t i j, IdealClears (E p)
      (MvPolynomial.eval (grid p) (shift p t i j)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hout : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ A)
    (hin : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ A)
    (hop : ∀ p (σ : F →ₐ[ℚ] ℂ) t i j,
      ‖σ (MvPolynomial.eval (grid p) (shift p t i j))‖ ≤ B) :
    ∀ p,
    let sample := (sliceMatrix (shift p) word (out.map MvPolynomial.C)
      (input.map MvPolynomial.C)).map (MvPolynomial.eval (grid p))
    let den := D * (E p ^ n * D)
    den ≠ ⊥ ∧
      (∀ i j, IdealClears den (sample i j)) ∧
      ∀ (σ : F →ₐ[ℚ] ℂ) i j, normalizedLogNorm den / Real.log 2 +
        Real.logb 2 (max 1 ‖σ (sample i j)‖) ≤
        normalizedLogNorm den / Real.log 2 +
          Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * A^2 * B^n)) := by
  intro p sample den
  let ops := fun t => (shift p t).map (MvPolynomial.eval (grid p))
  have heq : sample = sliceMatrix ops word out input := by
    unfold sample
    rw [sliceMatrix_map]
    have aux {I J : Type} (M : Matrix I J F) :
        (M.map MvPolynomial.C).map (MvPolynomial.eval (grid p)) = M := by
      ext i j : 1
      simp only [Matrix.map_apply, MvPolynomial.eval_C]
    rw [aux, aux]
  rw [heq]
  refine ⟨mul_ne_zero hD (mul_ne_zero (pow_ne_zero n (hE p)) hD), ?_, ?_⟩
  · intro i j
    rw [sliceMatrix_sliceK]
    simpa only [word_length] using
      sliceK_den ops word out input (E := E p) (hs p) ho hi (i.1, i.2, j)
  · intro σ i j
    rw [sliceMatrix_sliceK]
    refine add_le_add le_rfl ?_
    apply Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    apply max_le_max le_rfl
    have bound := sliceK_size ops word out input σ.toRingHom hA hB (hop p σ)
      (hout σ) (hin σ) (i.1, i.2, j)
    simp only [word_length] at bound
    exact bound

end Q484.OnePlaceFull
