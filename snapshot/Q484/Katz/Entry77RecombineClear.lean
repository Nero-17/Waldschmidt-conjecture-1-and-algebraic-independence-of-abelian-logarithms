import Q484.Katz.Entry77RecombineMass
namespace Q484.Katz
open Q484.Smooth MvPolynomial
set_option maxHeartbeats 1000000

theorem entry77RecombineClear {F : Type} [Field F]
    (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    {b₀ den : ℕ} {cost : ℝ}
    (hQ : ∀ m ∈ q.support, ∀ ψ : F →+* ℂ,
      Real.log (max 1 (simplexMass (MvPolynomial.map ψ (C (den : F) * Q m)))) ≤ 2*cost)
    (ψ : F →+* ℂ) :
    simplexMass (MvPolynomial.map ψ (C ((b₀*den : ℕ) : F) * entry77Recombine q Q)) ≤
      simplexMass (MvPolynomial.map ψ (C (b₀ : F)*q)) * Real.exp (2*cost) := by
  have split : C ((b₀*den : ℕ) : F) * entry77Recombine q Q =
      ∑ m ∈ q.support, rename (entry77SplitEquiv ∘ Sum.inl) (C (b₀ : F) * entry77Fixed q m) *
        rename (entry77SplitEquiv ∘ Sum.inr) (C (den : F) * Q m) := by
    rw [entry77Recombine,Finset.mul_sum,Nat.cast_mul,map_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul,map_mul,rename_C,rename_C]
    ring
  rw [split,map_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (simplexMass_partial (MvPolynomial.map ψ (C (b₀ : F)*q)) q.support) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [map_mul,map_rename,map_rename]
  have h := (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp (hQ m hm ψ)
  refine (simplexMass_mul _ _).trans (mul_le_mul ?_
    ((entry77RenameMass _ _).trans ((le_max_right _ _).trans h)) (simplexMass_nonneg _) (norm_nonneg _))
  refine (entry77RenameMass _ _).trans ?_
  rw [entry77Fixed,C_mul_monomial,map_monomial,coeff_map,coeff_C_mul]
  exact simplexMass_monomial _ _
#print axioms entry77RecombineClear
end Q484.Katz
