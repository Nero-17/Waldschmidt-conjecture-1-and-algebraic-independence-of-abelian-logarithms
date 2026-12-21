import JTNSevenChart

namespace Q484.Curve

variable {L : Type} [Field L] {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem n7_stacked_rank_as_rows (M : Matrix ι κ L) :
    M.rank = Module.finrank L (Submodule.span L (Set.range fun i => M i)) := by
  classical
  rw [← Matrix.rank_transpose M]
  exact Matrix.rank_eq_finrank_span_cols M.transpose

theorem n7_hit_stacked_rank {F S : Type} [Field F] [CommRing S] [IsDomain S]
    [Algebra F S] [Algebra F L] (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
    (a b : ι → S) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (M : Matrix ι κ L) :
    (Matrix.of fun i j => (x (a i) / x (b i)) * M i j).rank = M.rank := by
  rw [n7_stacked_rank_as_rows, n7_stacked_rank_as_rows M]
  exact n7_hit_stacked_finrank x t ht h a b ha hb M

end Q484.Curve
