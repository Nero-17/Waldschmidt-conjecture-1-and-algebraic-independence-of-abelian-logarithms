import Q484.Tensor.CouplingBound
namespace Q484.Tensor
open MvPolynomial
open scoped Classical
theorem u11Couple {F K I Node : Type} [Field F] [NormedField K]
    [Fintype I] [DecidableEq I] [Fintype Node] {k d : ℕ}
    (σ : F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (ff pp : Matrix I I F) (fc : (Fin k → Fin d) → Matrix I I F)
    (cut : ℕ) (h : Node → (Fin k → Fin d) → F)
    {B P D E : ℝ} (hB : 0 ≤ B) (hP : 0 ≤ P) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hff : ∀ i j, ‖σ (ff i j)‖ ≤ B) (hpp : ∀ i j, ‖σ (pp i j)‖ ≤ P)
    (hfc : ∀ t i j, ‖σ (fc t i j)‖ ≤ D)
    (hfac : ∀ n : ℕ, n < cut → ‖σ ((n.factorial : F)⁻¹)‖ ≤ E) :
    let H := ∑ u, ∑ t, ‖σ (h u t)‖
    (∀ u t, ‖σ (h u t)‖ ≤ H) ∧
    ∀ u i j, ‖σ (eval (h u) (couplingPolynomial ff pp fc cut i j))‖ ≤
      B * (E * (max 1 (max P (H * D))) ^ (cut - 1)) := by
  intro H
  have hh (u : Node) (t : Fin k → Fin d) : ‖σ (h u t)‖ ≤ H := by
    apply le_trans (Finset.single_le_sum (f := fun t => ‖σ (h u t)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ t))
    exact Finset.single_le_sum (f := fun v => ∑ t, ‖σ (h v t)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u)
  have pos : 0 ≤ H := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact ⟨hh,fun u => coupling_eval_uniform σ ultra ff pp fc cut (h u)
    hB hP hD pos hE hff hpp hfc (hh u) hfac⟩
end Q484.Tensor
