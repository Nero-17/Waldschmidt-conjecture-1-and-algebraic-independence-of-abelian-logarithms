import JZNSevenFraction

namespace Q484.Curve

variable {F S L ι κ : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)]
  [@IsScalarTower F S (FractionRing S) fs.toSMul
    (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  [Fintype ι] [Fintype κ]

theorem n7_fraction_specialization_witness
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1) (A : Matrix ι κ (FractionRing S)) :
    ∃ (r : Fin A.rank ↪ ι) (c : Fin A.rank ↪ κ),
      (A.submatrix r c).det ≠ 0 ∧
      ((A.map (n7_hit_fraction_alg x t ht h)).submatrix r c).det ≠ 0 ∧
      (A.map (n7_hit_fraction_alg x t ht h)).rank = A.rank ∧
      ∃ (d : S) (B : Matrix ι κ S), d ≠ 0 ∧ x d ≠ 0 ∧
        (∀ i j, algebraMap S (FractionRing S) (B i j) =
          algebraMap S (FractionRing S) d * A i j) ∧
        (∀ i j, n7_hit_fraction_alg x t ht h (A i j) = x (B i j) / x d) ∧
        (B.map x).rank = A.rank := by
  obtain ⟨r, c, hn⟩ := (n7_rank_greatest_minor A).1
  have hr := n7_fraction_stacked_rank_eq x t ht h A
  obtain ⟨d, B, hd, hx, hc, hv, _, hb⟩ := n7_fraction_stacked_entries x t ht h A
  exact ⟨r, c, hn, (n7_hit_fraction_minor_det_ne_zero_iff x t ht h A r c).mpr hn,
    hr, d, B, hd, hx, hc, hv, hb.symm.trans hr⟩

end Q484.Curve
