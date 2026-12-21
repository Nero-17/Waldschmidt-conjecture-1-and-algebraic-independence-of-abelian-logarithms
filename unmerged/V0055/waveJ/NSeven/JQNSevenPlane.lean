import JPNSevenChart

namespace Q484.Curve

variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L]

theorem n7_chart_trdeg_of_fraction
    (hk : Algebra.trdeg F (FractionRing S) ≤ 1) :
    Algebra.trdeg F S ≤ 1 := by
  let f := IsScalarTower.toAlgHom F S (FractionRing S)
  have hf : Function.Injective f := IsFractionRing.injective S (FractionRing S)
  have bound (s : Set S) (hs : AlgebraicIndependent F (fun z : s => (z : S))) :
      Cardinal.mk s ≤ 1 := by
    have hmap : AlgebraicIndependent F (fun z : s => f (z : S)) := by
      have he : MvPolynomial.aeval (fun z : s => f (z : S)) =
          f.comp (MvPolynomial.aeval (fun z : s => (z : S))) := by
        ext i
        simp
      unfold AlgebraicIndependent
      rw [he]
      exact hf.comp hs
    exact hmap.cardinalMk_le_trdeg.trans hk
  unfold Algebra.trdeg
  first | apply Cardinal.iSup_le | apply ciSup_le | apply sSup_le
  all_goals try exact ⟨⟨∅, by simp⟩⟩
  intro s
  first
  | exact bound s.val s.property
  | exact Cardinal.iSup_le fun hs => bound s hs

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
    ⟨fun h => hi (h.trans (map_zero x).symm), fun h => by rw [h, map_zero]⟩)

end Q484.Curve
