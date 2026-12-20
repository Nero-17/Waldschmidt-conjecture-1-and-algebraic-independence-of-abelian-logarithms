import Q484.Moving25.Operator
import Q484.OnePlaceFull.Joint

namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

/-- The two endpoint matrices need only the denominator D. Only the
operator denominator is charged once for each letter of the word. -/
theorem movingNodeHeight {F X V : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n m N ℓ size : ℕ}
    (places : Finset (Ideal (𝓞 F)))
    (shift : Ideal (𝓞 F) → Fin (m*ℓ) × Bool → Matrix X X (MvPolynomial V F))
    (grid : Ideal (𝓞 F) → V → Fin size → ℤ)
    (out : Matrix (sliceEndpoint n m N ℓ) X F)
    (input : Matrix X (sliceEndpoint n m N ℓ) F)
    (D : Ideal (𝓞 F)) (G : ↥places → (V → Fin size) → Ideal (𝓞 F))
    (hD : D ≠ ⊥) (hG : ∀ v i, G v i ≠ ⊥)
    (ho : ∀ i j, IdealClears D (out i j))
    (hi : ∀ i j, IdealClears D (input i j))
    (hs : ∀ v i t a b, IdealClears (G v i)
      (MvPolynomial.eval (fun k => (grid v.val k (i k) : F)) (shift v.val t a b)))
    {A B scale radius E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hout : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ A)
    (hin : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ A)
    (hop : ∀ (v : ↥places) (i : V → Fin size) (σ : F →ₐ[ℚ] ℂ) t a b,
      ‖σ (MvPolynomial.eval (fun k => (grid v.val k (i k) : F))
        (shift v.val t a b))‖ ≤ B)
    (budget : ∀ v i, normalizedLogNorm (D * (G v i ^ (m*ℓ) * D)) / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(m*ℓ+1) * A^2 * B^(m*ℓ))) ≤
        scale * radius^E) :
    ∀ (v : ↥places) (i : V → Fin size),
      SliceHeight ((sliceMatrix (shift v.val) word (out.map MvPolynomial.C)
        (input.map MvPolynomial.C)).map
          (MvPolynomial.eval (fun k => (grid v.val k (i k) : F)))) (scale * radius^E) := by
  intro v i
  obtain ⟨hne,hclear,hheight⟩ := movingAllNodeOperator
    (fun _ : V → Fin size => shift v.val)
    (fun j k => (grid v.val k (j k) : F)) out input D (G v) hD (hG v)
    ho hi (hs v) hA hB hout hin (hop v) i
  refine ⟨_, hne, ?_, fun _ _ => hclear _ _,
    fun σ _ _ => (hheight σ _ _).trans (budget v i)⟩
  apply le_trans _ (budget v i)
  exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_max_left _ _))

end Q484.OnePlaceFull
