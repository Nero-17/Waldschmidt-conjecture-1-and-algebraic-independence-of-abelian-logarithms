import Mathlib.Analysis.InnerProductSpace.Orientation

noncomputable section
namespace Q484.Unnumbered
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {w b : ℕ}

theorem hadamard (e : OrthonormalBasis (Fin w) ℝ E) (v : Fin w → E)
    (a : E →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin b)) (H : Fin w → ℝ)
    (hH : ∀ j, 0 ≤ H j) (h : ∀ j i, |a (v j) i| ≤ H j) :
    |(Matrix.of fun i j => e.repr (v j) i).det| ≤
      (Real.sqrt b)^w * ∏ j, H j := by
  letI : Fact (Module.finrank ℝ E = w) := ⟨by
    simpa using Module.finrank_eq_card_basis e.toBasis⟩
  have hd := e.toBasis.orientation.abs_volumeForm_apply_le v
  rw [e.toBasis.orientation.volumeForm_robust' e] at hd
  change |e.toBasis.det v| ≤ _
  refine hd.trans ?_
  calc
    _ ≤ ∏ j, Real.sqrt b * H j := by
      refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg (v j)) ?_
      intro j _
      rw [← a.norm_map, EuclideanSpace.norm_eq]
      have hs : ∑ i, ‖a (v j) i‖ ^ 2 ≤ ∑ _i : Fin b, (H j)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h j i) 2
      simpa [Real.sqrt_mul (Nat.cast_nonneg b), Real.sqrt_sq (hH j)] using Real.sqrt_le_sqrt hs
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

end Q484.Unnumbered
#print axioms Q484.Unnumbered.hadamard


