import JABShiftAdj
import JABShiftSurj

namespace Q484.Main
open Finset MvPolynomial

theorem selected_shift_adj_cost {K I J σ W : Type} [Field K] [Fintype I]
    [Nonempty I] [DecidableEq I] [Fintype J] [Fintype W]
    (target : I ↪ (σ →₀ ℕ)) (shift : J → σ →₀ ℕ) (gen : J → MvPolynomial σ K)
    (h : ∀ i, ∃ a : J → K, ∑ j, C (a j) * (monomial (shift j) (1 : K) * gen j) =
      monomial (target i) (1 : K))
    (ab : W → K →*₀ ℝ) (weight : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) (pos : ∀ w x, 0 ≤ ab w x)
    (neg : ∀ w x, ab w (-x) = ab w x) (arch : W → Bool)
    (tri : ∀ w x y, ab w (x + y) ≤
      if arch w then ab w x + ab w y else max (ab w x) (ab w y))
    (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ i j, (∑ w, weight w * max 0
      (Real.log (ab w (jab_product_matrix target shift gen i j)))) ≤ B) :
    ∃ e : I ↪ J, ((jab_product_matrix target shift gen).submatrix id e).det ≠ 0 ∧
      ∃ cost : W → ℝ, (∀ w, 0 ≤ cost w) ∧
        (∀ w i j, max 0 (Real.log (ab w
          (((jab_product_matrix target shift gen).submatrix id e).adjugate i j))) +
          Real.log (if arch w then (Fintype.card I : ℝ) else 1) ≤ cost w) ∧
        (∑ w, weight w * cost w) ≤ (Fintype.card I : ℝ)^2 *
          ((∑ w, weight w * Real.log (if arch w then (Fintype.card (Equiv.Perm I) : ℝ) else 1)) +
          (Fintype.card I : ℝ) * ((Fintype.card I : ℝ)^2 * B)) +
          ∑ w, weight w * Real.log (if arch w then (Fintype.card I : ℝ) else 1) := by
  obtain ⟨e, he⟩ := jab_product_selected target shift gen h
  exact ⟨e, he, shift_adj_cost ab weight hw pos neg arch tri
    ((jab_product_matrix target shift gen).submatrix id e) B hB (fun i j => hc i (e j))⟩

end Q484.Main
#print axioms Q484.Main.selected_shift_adj_cost
