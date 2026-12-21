import JPNSevenChart
namespace Q484.Curve
theorem n7_hit_scaled_minor_ne_zero
    {F S L : Type} [Field F] [CommRing S] [IsDomain S]
    [Field L] [Algebra F S] [Algebra F L]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1)
    (a b : ι → S) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (M : Matrix ι ι L) (hM : M.det ≠ 0) :
    (Matrix.of fun i j => (x (a i) / x (b i)) * M i j).det ≠ 0 := by
  have he :
      (Matrix.of fun i j => (x (a i) / x (b i)) * M i j) =
        Matrix.diagonal (fun i => x (a i) / x (b i)) * M := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr ?_) hM
  intro i _
  exact n7_hit_trdeg_fraction x t ht h (a i) (b i) (ha i) (hb i)
end Q484.Curve
