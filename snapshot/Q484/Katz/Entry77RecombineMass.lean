import Q484.Katz.Entry77Recombine
import Q484.Smooth.SimplexMass
namespace Q484.Katz
open Q484.Smooth MvPolynomial

theorem entry77RenameMass {V W : Type} (f : V → W) (p : MvPolynomial V ℂ) :
    simplexMass (rename f p) ≤ simplexMass p := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial]
  exact simplexMass_monomial _ _

theorem entry77RecombineMass {F : Type} [Field F] (ψ : F →+* ℂ)
    (q : MvPolynomial Entry77Vars F)
    (Q : (Entry77Vars →₀ ℕ) → MvPolynomial (Fin 2 × Fin 3) F)
    {D : ℝ} (hQ : ∀ m ∈ q.support, simplexMass (MvPolynomial.map ψ (Q m)) ≤ D) :
    simplexMass (MvPolynomial.map ψ (entry77Recombine q Q)) ≤
      simplexMass (MvPolynomial.map ψ q) * D := by
  simp only [entry77Recombine,map_sum,map_mul,map_rename]
  conv_rhs =>
    unfold simplexMass
    rw [support_map_of_injective _ ψ.injective, Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  refine (simplexMass_mul _ _).trans (mul_le_mul ?_
    ((entry77RenameMass _ _).trans (hQ m hm)) (simplexMass_nonneg _) (norm_nonneg _))
  refine (entry77RenameMass _ _).trans ?_
  rw [entry77Fixed,map_monomial,coeff_map]
  exact simplexMass_monomial _ _
#print axioms entry77RecombineMass
end Q484.Katz
