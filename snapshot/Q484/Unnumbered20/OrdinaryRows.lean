import Q484.Unnumbered.OrdinaryRatios

namespace Q484.Unnumbered
open Matrix MvPolynomial
variable {K k : Type*} [Field K] [Field k] [Algebra k K]

private theorem classify_rows (R F : Matrix (Fin 2) (Fin 2) K)
    (hR : IsUnit R) (a : Fin 2 → K) (ha : Function.Injective a)
    (he : R * F = diagonal a * R) (x : Fin 2 → K) (t : K) (hx : x ≠ 0)
    (h : x ᵥ* F = t • x) :
    ∃ i, t = a i ∧ ∃ c : K, x = c • R i := by
  let y := x ᵥ* R⁻¹
  have hy : y ᵥ* R = x := by
    rw [show y = x ᵥ* R⁻¹ from rfl, vecMul_vecMul,
      nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR), vecMul_one]
  have hd : y ᵥ* diagonal a = t • y := by
    apply vecMul_injective_of_isUnit hR
    change (y ᵥ* diagonal a) ᵥ* R = (t • y) ᵥ* R
    rw [vecMul_vecMul, ← he, ← vecMul_vecMul, smul_vecMul, hy, h]
  have ht (i) (hi : y i ≠ 0) : t = a i := by
    apply mul_left_cancel₀ hi
    simpa [vecMul_diagonal, mul_comm] using (congrFun hd i).symm
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra! hh
    exact hx (by rw [← hy, show y = 0 from funext hh, zero_vecMul])
  refine ⟨i, ht i hi, y i, ?_⟩
  rw [← hy]
  funext j
  change (∑ l, y l * R l j) = y i * R i j
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro l _ hli
  have hz : y l = 0 := by
    by_contra hn
    exact hli (ha ((ht l hn).symm.trans (ht i hi)))
  rw [hz, zero_mul]

theorem ordinary_eigenrows (R₀ Bp C F : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀) (transport : C * Bp = Bp * F)
    (weighted : ∀ (q : MvPolynomial (Fin 2 × Fin 2) k) (d : ℕ) (w : ℕ × ℕ),
      0 < d → q.IsHomogeneous d → IsWeightedHomogeneous ordinaryWeight q w →
      q ≠ 0 → aeval (fun s => (R₀ * Bp) s.1 s.2) q ≠ 0) :
    (∀ i j, (R₀ * Bp) i j ≠ 0) ∧
    AlgebraicIndependent k (fun i => (R₀ * Bp) i 0 / (R₀ * Bp) i 1) ∧
    (∀ i, ((R₀ * Bp) i) ᵥ* F = a i • (R₀ * Bp) i) ∧
    (∀ (x : Fin 2 → K) (t : K), x ≠ 0 → x ᵥ* F = t • x →
      ∃ i, t = a i ∧ ∃ c : K, x = c • (R₀ * Bp) i) := by
  have he : R₀ * Bp * F = diagonal a * (R₀ * Bp) := by
    rw [Matrix.mul_assoc, ← transport, ← Matrix.mul_assoc, cm, Matrix.mul_assoc]
  obtain ⟨nz, ai⟩ := ordinary_ratios R₀ Bp weighted
  refine ⟨nz, ai, ?_, classify_rows _ _ (basis.mul period) a distinct he⟩
  intro i
  funext j
  change (R₀ * Bp * F) i j = a i * (R₀ * Bp) i j
  rw [he, diagonal_mul]

#print axioms ordinary_eigenrows
end Q484.Unnumbered

/- Source and specialization for manuscript lines 4936–4948.
Fan–Wan, Hexagon 2612.01654v1, printed pages. Take a non-CM elliptic
curve over ℚ with a nontorsion rational point and good ordinary reduction,
and read algebraic coefficients in the chosen embedding into ℂₚ.
In §9.1, pp. 43–44, Bp = L⁻¹ has determinant one, and (9.1) gives
R₀ = !![1,0;c₀,1] with algebraic c₀. These supply period and basis.
Theorem 9.1, p. 44, with Lemma 10.1, p. 46, gives weighted on the
two pure copies in directions (1,0) and (0,1). The proof of Corollary
10.2, p. 47, identifies their actual values with the two columns of
this very R₀ * Bp. The two row weights are (1,0) and (0,1).

Proposition 7.1, p. 35, transports a unit-root generator as a row
λ₀ ↦ λ₀ L⁻¹ in the ordered basis (ω,η). Its statement only identifies
that one line. For transport on both rows one needs Frobenius compatibility
of crystalline comparison (compare §14 and pp. 86–87 on the inverse Taylor
transport). Use the same linear Frobenius power on both fibres, acting
on rows on the right, so C * Bp = Bp * F. The geometric specialization
also needs the canonical lift's Frobenius to act on the two CM lines of
§9.1 by distinct eigenvalues (ordinary slopes). These identifications
and the weighted nonvanishing input remain explicit in ordinary_eigenrows.
-/
