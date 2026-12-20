import Q484.Rank.AffineIdeal

namespace Q484.Unnumbered
open MvPolynomial Matrix Q484.Rank

/-- §1, line 78. Adjoining one logarithm preserves the two affine generators. -/
theorem elliptic_mixed_example {K L : Type*} [Field K] [Field L] [Algebra K L]
    (u v z : L) (c : K) (h : AlgebraicIndependent K ![u,v,z]) :
    RingHom.ker (aeval ![u,v,2*u,2*v + algebraMap K L c,z] :
      MvPolynomial (Fin 5) K →ₐ[K] L) =
      Ideal.span {X 2 - 2 * X 0, X 3 - 2 * X 1 - C c} := by
  let A : Matrix (Fin 5) (Fin 3) K := !![1,0,0;0,1,0;2,0,0;0,2,0;0,0,1]
  let b : Fin 5 → K := ![0,0,0,c,0]
  have eq : ![u,v,2*u,2*v + algebraMap K L c,z] =
      fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * ![u,v,z] j := by
    funext i
    have htwo : algebraMap K L 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
    fin_cases i <;> simp [b, A, Fin.sum_univ_succ, add_comm, htwo]
  apply le_antisymm
  · rw [eq, affineIdeal_of_independent A b h]
    apply Ideal.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change w ᵥ* A = 0 at hw
    have h0 := congrFun hw 0
    have h1 := congrFun hw 1
    have h2 := congrFun hw 2
    simp [vecMul, dotProduct, A, Fin.sum_univ_succ] at h0 h1 h2
    have e0 : w 0 = -(w 2 * 2) := by linear_combination h0
    have e1 : w 1 = -(w 3 * 2) := by linear_combination h1
    have hw' : affineEquation b w =
        C (w 2) * (X 2 - 2 * X 0) + C (w 3) * (X 3 - 2 * X 1 - C c) := by
      have hc : (C (2 : K) : MvPolynomial (Fin 5) K) = 2 := by
        rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
      simp [affineEquation, b, Fin.sum_univ_succ, e0, e1, h2, hc]
      ring
    rw [hw']
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl <;> simp [RingHom.mem_ker, ← one_add_one_eq_two]

#print axioms elliptic_mixed_example
end Q484.Unnumbered

