import JLAppRoot
import JLAppEdge

namespace Q484.Crystal.NeroFirstCopy
open Q484.Spectral Q484.OneEquation Q484.Tensor Q484.Perimeter Real
open scoped Classical

/-- Edge product budgets with an arbitrary planar root, including the
case where the index set of the whole tensor is empty. -/
theorem ordinary_root_product_capacity25 {S E : Type} [Fintype S] [Fintype E]
    (p : S → ℝ × ℝ) (D : S → Type) [∀ i, Fintype (D i)]
    (Z : (∀ i, D i) → ℝ) (M : ℝ) (hM : 0 ≤ M) (c : ℝ × ℝ)
    (route : E → Finset S) (length : E → ℝ)
    (path : ∀ i, cartesianLength c (p i) ≤
      ∑ e, if i ∈ route e then length e else 0)
    (budget : (∑ e, length e *
      (log (∏ i ∈ route e, (Fintype.card (D i) : ℝ)) / log 2)) ≤ M) :
    ∀ T ∈ ordinaryTargets, ∀ a : ℝ, 0 < a → ∀ y : S → T.Y,
      (∀ i j, a * T.dist (y i) (y j) ≤ cartesianLength (p i) (p j)) →
      a * T.cost S y D (fun i => (Z i : ℂ)) ≤ M := by
  by_cases inhabited : Nonempty (∀ i, D i)
  · obtain ⟨x⟩ := inhabited
    apply ordinary_root_transport25 p D Z M hM c
      (fun e i => if i ∈ route e then length e else 0) path
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) budget
    intro e _
    have nz : ∀ i ∈ route e, (Fintype.card (D i) : ℝ) ≠ 0 := by
      intro i _
      exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (D i) from ⟨x i⟩)).ne'
    rw [Real.log_prod nz, Finset.sum_div, Finset.mul_sum]
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    have eq : Finset.univ.filter (fun i => i ∈ route e) = route e := by
      ext i
      simp
    rw [eq]
  · intro T hT a _ y _
    have zero : (fun i => (Z i : ℂ)) = (0 : (∀ i, D i) → ℂ) := by
      funext i
      exact (inhabited ⟨i⟩).elim
    rw [zero, hT.1.zero S y D, mul_zero]
    exact hM

end Q484.Crystal.NeroFirstCopy
