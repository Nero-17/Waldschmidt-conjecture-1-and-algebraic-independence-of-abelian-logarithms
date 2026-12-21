import JTNSevenPlane

namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L]
  [Algebra F S] [Algebra F L]

-- Lines 4648–4649. An invertible change of the evaluated row basis
-- preserves the stacked rank, even if it changes the witnessing minor.
theorem n7_hit_row_change_rank (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (M : Matrix ι κ S) (B : Matrix ι ι L) (hb : B.det ≠ 0) :
    (B * M.map x).rank = (M.map (algebraMap S (FractionRing S))).rank := by
  rw [Matrix.rank_mul_eq_right_of_isUnit_det B (M.map x) (isUnit_iff_ne_zero.mpr hb)]
  exact n7_hit_rank_fraction x t ht hk M

theorem n7_hit_row_change_nonzero (x : S →ₐ[F] L) (t : S)
    (ht : Transcendental F (x t)) (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι κ S) (B : Matrix ι ι L) (hb : B.det ≠ 0) :
    B * M.map x ≠ 0 ↔ M ≠ 0 := by
  have hi := n7_hit_fraction_direct_injective x t ht hk
  have hu := isUnit_iff_ne_zero.mpr hb
  apply not_congr
  constructor
  · intro h
    have he := congrArg (fun N : Matrix ι κ L => B⁻¹ * N) h
    change B⁻¹ * (B * M.map x) = B⁻¹ * (0 : Matrix ι κ L) at he
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_zero] at he
    ext i j
    apply hi
    change x (M i j) = x 0
    rw [map_zero]
    exact congrArg (fun N : Matrix ι κ L => N i j) he
  · rintro rfl
    have he : (0 : Matrix ι κ S).map x = 0 := by
      ext i j
      exact map_zero x
    rw [he, Matrix.mul_zero]
end Q484.Curve
