import Q484.Curve.PivotRows
namespace Q484.Curve
open Module
universe u
theorem tower1438Graph {ι F : Type*} {K L : Type u}
    [Fintype ι] [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    (r a : ι → ℕ)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (value deriv : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) → K)
    (hv : ∀ j q, algebraMap K L (value j (.inr q)) =
      ∑ t, algebraMap K L (value j (.inl t)) * x ⟨j, t, q⟩)
    (hd : ∀ j q, algebraMap K L (deriv j (.inr q)) =
      ∑ t, algebraMap K L (deriv j (.inl t)) * x ⟨j, t, q⟩) :
    DominantCurveIncidence r a (fun j =>
      finrank K (Submodule.span K {value j, deriv j})) := by
  classical
  let U := fun j => Submodule.span K {value j, deriv j}
  refine curve_arbitrary_incidence r a x hx hk U ?_
  intro j z hz
  change z ∈ Submodule.span K {value j, deriv j} at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hv j
    · exact hd j
  | zero =>
    intro q
    simp
  | add u v _ _ hu hw =>
    intro q
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [hu q, hw q]
  | smul c u _ hu =>
    intro q
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
    rw [hu q, Finset.mul_sum]

#print axioms tower1438Graph
end Q484.Curve
