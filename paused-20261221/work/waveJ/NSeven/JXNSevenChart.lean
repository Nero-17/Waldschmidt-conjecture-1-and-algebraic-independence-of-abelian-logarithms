import JTNSevenPlane
import JWNSevenChart

namespace Q484.Curve

theorem n7_hit_stacked_fraction_rank {F S L : Type} [Field F] [CommRing S]
    [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (hk : Algebra.trdeg F (FractionRing S) ≤ 1) (a b : ι → S) (c d : κ → S)
    (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hc : ∀ j, c j ≠ 0) (hd : ∀ j, d j ≠ 0)
    (M : Matrix ι κ (FractionRing S)) :
    (Matrix.of fun i j => (x (a i) / x (b i)) * ((x (c j) / x (d j)) *
      n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction hk) (M i j))).rank = M.rank := by
  let f := n7_hit_fraction x t ht (n7_chart_trdeg_of_fraction hk)
  exact (n7_hit_stacked_both_rank x t ht (n7_chart_trdeg_of_fraction hk)
    a b c d ha hb hc hd (M.map f)).2.trans (n7_rank_map_field f M)

end Q484.Curve
