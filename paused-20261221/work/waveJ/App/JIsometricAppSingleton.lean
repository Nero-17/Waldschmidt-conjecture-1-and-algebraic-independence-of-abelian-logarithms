import Q484.Perimeter.Raw
namespace Q484.Perimeter
open Q484.Spectral
open scoped Classical

variable {𝕜 S : Type} [Field 𝕜] [Fintype S] [Subsingleton S]
    {Δ : Set (ℝ × ℝ) → ℝ}

private theorem singleDiagonal1444 (I : Set S) (hi : I.Nonempty)
    (D : Type) (x : ∀ i, i ∈ I → D) :
    Scalar.fullDiagonal (𝕜 := 𝕜) I D x = 1 := by
  obtain ⟨i,hi⟩ := hi
  refine if_pos ⟨x i hi, ?_⟩
  intro j hj
  have h := Subsingleton.elim j i
  subst j
  rfl

private theorem singleCostLE1444 (R : Raw 𝕜 Δ) (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (I : Set S) (hi : I.Nonempty)
    (D E : Type) [Fintype D] [Fintype E] [Nonempty D] [Nonempty E] :
    R.cost S p (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) ≤
      R.cost S p (fun i => i ∈ I → E) (Scalar.fullDiagonal I E) := by
  classical
  let e : E := Classical.choice ‹Nonempty E›
  let y₀ : ∀ i, i ∈ I → E := fun _ _ => e
  let M : ∀ i, Matrix (i ∈ I → D) (i ∈ I → E) 𝕜 :=
    fun i _ y => if y = y₀ i then 1 else 0
  have he : Scalar.contractSites M (Scalar.fullDiagonal I E) = Scalar.fullDiagonal I D := by
    funext x
    rw [singleDiagonal1444 I hi D x, Scalar.contractSites, Finset.sum_eq_single y₀]
    · simp [M, singleDiagonal1444 I hi E]
    · intro y _ hy
      obtain ⟨i, hi'⟩ := Function.ne_iff.mp hy
      have hz : (∏ j, M j (x j) (y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi')
      rw [hz, zero_mul]
    · simp
  have hn (A : Type) [Nonempty A] : Scalar.fullDiagonal (𝕜 := 𝕜) I A ≠ 0 := by
    intro h
    have h' := congrFun h (fun _ _ => Classical.choice ‹Nonempty A›)
    rw [singleDiagonal1444 I hi A] at h'
    exact one_ne_zero h'
  have h := R.mono S p hp _ _ M (Scalar.fullDiagonal I E) (hn E) (by rw [he]; exact hn D)
  rwa [he] at h

theorem singleCost1444 (R : Raw 𝕜 Δ) (p : S → ℝ × ℝ)
    (hp : Function.Injective p) (I : Set S) (hi : I.Nonempty)
    (D : Type) [Fintype D] [Nonempty D] :
    R.cost S p (fun i => i ∈ I → D) (Scalar.fullDiagonal I D) = Δ (p '' I) := by
  exact (le_antisymm (singleCostLE1444 R p hp I hi D (Fin 2))
    (singleCostLE1444 R p hp I hi (Fin 2) D)).trans (R.binary S p hp I hi)

end Q484.Perimeter
