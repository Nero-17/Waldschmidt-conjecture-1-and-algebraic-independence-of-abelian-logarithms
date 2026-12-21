import JVNSevenChart

namespace Q484.Curve

theorem n7_hit_stacked_both_rank {F S L : Type} [Field F] [CommRing S]
    [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1) (a b : ι → S) (c d : κ → S)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0) (M : Matrix ι κ L) :
    (Matrix.of fun i j => (x (a i) / x (b i)) * ((x (c j) / x (d j)) * M i j)) =
      (Matrix.of fun i j => (x (c j) / x (d j)) * ((x (a i) / x (b i)) * M i j)) ∧
    (Matrix.of fun i j => (x (a i) / x (b i)) * ((x (c j) / x (d j)) * M i j)).rank =
      M.rank := by
  constructor
  · ext i j
    exact mul_left_comm _ _ _
  · exact (n7_hit_stacked_rank x t ht h a b ha hb
      (Matrix.of fun i j => (x (c j) / x (d j)) * M i j)).trans
        (n7_hit_stacked_column_rank x t ht h c d hc hd M)

end Q484.Curve
