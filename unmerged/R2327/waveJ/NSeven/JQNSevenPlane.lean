import JPNSevenChart

namespace Q484.Curve

variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L]

theorem n7_chart_trdeg_of_fraction
    (hk : Algebra.trdeg F (FractionRing S) ≤ 1) :
    Algebra.trdeg F S ≤ 1 := by
  exact (Algebra.trdeg_le_of_injective (IsScalarTower.toAlgHom F S (FractionRing S))
    (IsFractionRing.injective S (FractionRing S))).trans hk

-- Q484_Heights_Frobenius.tex, lines 4648–4649. A nonzero minor stays
-- nonzero under evaluation at the transcendental point.
theorem n7_hit_minor_of_fraction (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι S) :
    (M.map x).det ≠ 0 ↔ M.det ≠ 0 := by
  have hi := n7_hit_trdeg_injective x t ht (n7_chart_trdeg_of_fraction hk)
  have hd : (M.map x).det = x M.det := (RingHom.map_det x.toRingHom M).symm
  rw [hd]
  exact not_congr (show x M.det = 0 ↔ M.det = 0 from
    ⟨fun h => hi (h.trans (map_zero x).symm), fun h => h ▸ map_zero x⟩)

end Q484.Curve
