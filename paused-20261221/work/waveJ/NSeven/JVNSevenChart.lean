import JUNSevenChart
namespace Q484.Curve
theorem n7_hit_stacked_column_rank {F S L : Type} [Field F] [CommRing S]
    [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1) (a b : κ → S)
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (M : Matrix ι κ L) :
    (Matrix.of fun i j => (x (a j) / x (b j)) * M i j).rank = M.rank := by
  classical
  calc
    _ = (Matrix.of fun j i => (x (a j) / x (b j)) * M.transpose j i).rank :=
      (Matrix.rank_transpose (Matrix.of fun i j => (x (a j) / x (b j)) * M i j)).symm
    _ = M.transpose.rank := n7_hit_stacked_rank x t ht h a b ha hb M.transpose
    _ = M.rank := Matrix.rank_transpose M
end Q484.Curve
