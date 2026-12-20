import Q484.CrystalFull.JetShiftComparison

namespace Q484.CrystalFull
variable {τ R K : Type*} [CommRing R] [NormedField K] [Fintype τ]

theorem jetModelLine (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1)
    (c d : τ → R) (z : τ → K) (close : ∀ k, ‖i (c k)-z k‖ < 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧
      (∀ k, ‖i (c k)-z k‖ ≤ s) ∧ (∀ k, ‖i (d k)‖ ≤ 1) ∧
      ∀ k : τ, MvPolynomial.aeval (jetShiftLine (fun j => i (c j)-z j) (fun j => i (d j)))
        (MvPolynomial.C (z k) + MvPolynomial.X k) =
        Polynomial.aeval (PowerSeries.X : PowerSeries K)
          ((Polynomial.C (c k) + Polynomial.X * Polynomial.C (d k)).map i) := by
  classical
  let S := insert 0 (Finset.univ.image fun j => ‖i (c j)-z j‖)
  have ne : S.Nonempty := Finset.insert_nonempty _ _
  refine ⟨S.max' ne,Finset.le_max' S 0 (Finset.mem_insert_self _ _),?_,?_,fun k => hi _,?_⟩
  · have mem := S.max'_mem ne
    rcases Finset.mem_insert.mp mem with h0|hj
    · rw [h0]; exact zero_lt_one
    obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hj
    rw [← heq]
    exact close j
  · intro j
    exact Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  · intro k
    simp only [Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X,
      map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, jetShiftLine]
    change PowerSeries.C (z k) + (PowerSeries.C (i (c k) - z k) +
      PowerSeries.X * PowerSeries.C (i (d k))) =
      PowerSeries.C (i (c k)) + PowerSeries.X * PowerSeries.C (i (d k))
    rw [map_sub]
    ring

end Q484.CrystalFull
