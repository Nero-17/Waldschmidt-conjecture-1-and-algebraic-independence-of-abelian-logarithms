import JYNSevenFraction
import Q484.Local.RankMinor
namespace Q484.Curve
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K]
theorem n7_rank_greatest_minor (A : Matrix ι κ K) :
    IsGreatest (n7_minor_orders A) A.rank := by
  classical
  constructor
  · obtain ⟨r, c, hd⟩ := Q484.Local.exists_rank_minor A
    have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    have hr : Function.Injective r := by
      intro i j hij
      apply (Matrix.linearIndependent_row_iff_isUnit.mpr hu).injective
      funext k
      change A (r i) (c k) = A (r j) (c k)
      rw [hij]
    have hc : Function.Injective c := by
      intro i j hij
      apply (Matrix.linearIndependent_col_iff_isUnit.mpr hu).injective
      funext k
      change A (r k) (c i) = A (r k) (c j)
      rw [hij]
    exact ⟨⟨r, hr⟩, ⟨c, hc⟩, hd⟩
  · rintro n ⟨r, c, hd⟩
    have hr := Matrix.rank_of_det_ne_zero hd
    rw [Fintype.card_fin] at hr
    exact hr.symm.le.trans (Matrix.rank_submatrix_le A r c)

theorem n7_rank_eq_max_minor (A : Matrix ι κ K) :
    A.rank = sSup (n7_minor_orders A) :=
  (n7_rank_greatest_minor A).unique (n7_minor_order_isGreatest A)

variable {F S L : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
theorem n7_fraction_stacked_rank_eq
    (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
    (h : Algebra.trdeg F S ≤ 1) (A : Matrix ι κ (FractionRing S)) :
    (A.map (n7_hit_fraction_alg x t ht h)).rank = A.rank := by
  rw [n7_rank_eq_max_minor, n7_rank_eq_max_minor A,
    n7_fraction_alg_minor_orders x t ht h A]
end Q484.Curve
