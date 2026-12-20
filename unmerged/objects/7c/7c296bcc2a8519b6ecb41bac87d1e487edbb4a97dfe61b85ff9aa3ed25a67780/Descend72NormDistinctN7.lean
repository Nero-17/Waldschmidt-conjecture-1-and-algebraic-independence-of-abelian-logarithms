import Q484.CrystalFull.Descend72NormEvalN7

namespace Q484.CrystalFull

theorem descend72NormDistinctN7 {R B K n : Type*} [CommRing R] [CommRing B] [Field K]
    [Algebra R B] [Algebra R K] [Fintype n] [DecidableEq n]
    (b : Module.Basis n R B) (φ : n → B →ₐ[R] K) (inj : Function.Injective φ) :
    (Matrix.of fun i j => φ i (b j)).det ≠ 0 := by
  let P : Matrix n n K := Matrix.of fun i j => φ i (b j)
  suffices IsUnit P.transpose by
    have h := ((Matrix.isUnit_iff_isUnit_det P.transpose).mp this).ne_zero
    rwa [Matrix.det_transpose] at h
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  have hb (j : n) : ∑ i, (u i - v i) * φ i (b j) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (by
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, Matrix.of_apply,
        mul_comm] using congrFun huv j)
  have hall (x : B) : ∑ i, (u i - v i) * φ i x = 0 := by
    have e (i : n) : φ i x = ∑ j, algebraMap R K (b.repr x j) * φ i (b j) := by
      simpa only [map_sum, Algebra.smul_def, map_mul, (φ i).commutes] using
        (congrArg (φ i) (b.sum_repr x)).symm
    simp only [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [mul_left_comm (u _ - v _) (algebraMap R K _)]
    rw [← Finset.mul_sum, hb, mul_zero]
  funext i
  have vanish (s : Finset n) (hi : i ∉ s) (c : n → K)
      (support : ∀ j, j ≠ i → j ∉ s → c j = 0)
      (rel : ∀ x : B, ∑ j, c j * φ j x = 0) : c i = 0 := by
    induction s using Finset.induction_on generalizing c with
    | empty =>
      have h := rel 1
      rw [Finset.sum_eq_single i] at h
      · simpa using h
      · intro j _ hji
        rw [support j hji (by simp), zero_mul]
      · simp
    | @insert j s hj ih =>
      have hne : i ≠ j := fun h => hi (by simp [h])
      have hs : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      have sep : ∃ y : B, φ i y ≠ φ j y := by
        by_contra! h
        exact hne (inj (AlgHom.ext h))
      obtain ⟨y, hy⟩ := sep
      have hz := ih hs (fun k => c k * (φ k y - φ j y)) (by
        intro k hki hks
        by_cases hk : k = j
        · subst k
          simp
        · rw [support k hki (by simp [hk,hks]), zero_mul]) (by
        intro x
        calc
          _ = (∑ k, c k * φ k (x*y)) - (∑ k, c k * φ k x) * φ j y := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k _
            rw [map_mul]
            ring
          _ = 0 := by rw [rel, rel, zero_mul, sub_zero])
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hy)
  exact sub_eq_zero.mp (vanish (Finset.univ.erase i) (by simp) (fun j => u j - v j)
    (fun j hji hj => False.elim (hj (by simp [hji]))) hall)

#print axioms descend72NormDistinctN7
end Q484.CrystalFull

