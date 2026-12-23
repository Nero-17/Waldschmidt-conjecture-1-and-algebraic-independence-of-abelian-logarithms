import U24SeparateDegrees
import Q484.Unnumbered.OrdinaryRatios

namespace Q484.U24SeparateDegrees
open MvPolynomial Q484.Unnumbered
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem separateWeight (p : MvPolynomial (Fin 2) k) :
    IsWeightedHomogeneous ordinaryWeight (Q p) (p.degreeOf 0, p.degreeOf 1) := by
  intro d hd
  have rows := row_degree p (mem_support_iff.mpr hd)
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have first (n : ℕ) : n • ((1,0) : ℕ × ℕ) = (n,0) := by
    change (n • (1 : ℕ), n • (0 : ℕ)) = _
    simp
  have second (n : ℕ) : n • ((0,1) : ℕ × ℕ) = (0,n) := by
    change (n • (0 : ℕ), n • (1 : ℕ)) = _
    simp
  have w₀ (i : Fin 2) : ordinaryWeight (0,i) = (1,0) := rfl
  have w₁ (i : Fin 2) : ordinaryWeight (1,i) = (0,1) := rfl
  simp only [w₀,w₁,first,second]
  apply Prod.ext <;> simp [rows]

/- U24_Clear, lines 4941–4944. At the ordinary_eigenrows call to ordinary_ratios
use separateWeightClear for its independence component on R₀ * Bp. The missing
U24_FW specialization must supply weighted for those very two pure columns.
The second theorem eliminates both denominator hypotheses by testing X (i,1).
Neither theorem certifies FW or the original parent. -/
theorem separateWeightClear (R₀ Bp : Matrix (Fin 2) (Fin 2) K)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0)
    (den : ∀ i, (R₀ * Bp) i 1 ≠ 0) :
    AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) := by
  let x := fun s : Fin 2 × Fin 2 => (R₀ * Bp) s.1 s.2
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hne
  have vanishes : aeval x (Q p) = 0 := by
    rw [evaluate p x den]
    change _ * aeval (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) p = 0
    rw [hp,mul_zero]
  apply weighted (Q p * X (0,1)) (p.degreeOf 0 + p.degreeOf 1 + 1) _
    (Nat.succ_pos _) ((homogeneous p).mul (isHomogeneous_X k _))
    ((separateWeight p).mul (isWeightedHomogeneous_X k ordinaryWeight _))
    (mul_ne_zero (Q_ne_zero p hne) (X_ne_zero _))
  change aeval x (Q p * X (0,1)) = 0
  rw [map_mul,vanishes,zero_mul]

theorem separateWeightRows (R₀ Bp : Matrix (Fin 2) (Fin 2) K)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0) :
    (∀ i j, (R₀ * Bp) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) := by
  have nz (i j : Fin 2) : (R₀ * Bp) i j ≠ 0 := by
    simpa only [aeval_X] using weighted (X (i,j)) 1 _ Nat.one_pos
      (isHomogeneous_X k _) (isWeightedHomogeneous_X k ordinaryWeight _) (X_ne_zero _)
  exact ⟨nz,separateWeightClear R₀ Bp weighted (fun i => nz i 1)⟩

#print axioms separateWeight
#print axioms separateWeightClear
#print axioms separateWeightRows
end Q484.U24SeparateDegrees
