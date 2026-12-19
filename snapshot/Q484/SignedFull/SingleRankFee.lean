import Q484.SignedFull.PhysicalCorrectionRank

namespace Q484.HeightGrid
open Q484.Local MvPolynomial

theorem singleRankFee {X F V : Type} [Fintype X] [DecidableEq X] [Field F]
    {c deleted : ℕ} {R : ℝ} (hR : 0 < R) (hc : 1+6*(c:ℝ) ≤ R)
    (T U : Matrix X X F) (π : Equiv.Perm X)
    (ht : ((1-T).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)))
    (hu : ((1-U).rank:ℝ)*R^31 ≤ (Fintype.card X:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*R^31 ≤ Fintype.card X)
    (lift : Matrix X X F)
    (hl : lift.rank ≤ deleted + (1-U).rank + (1-waveShear π T).rank)
    (op : Matrix X X (MvPolynomial V F)) (y : V → F) (τ : F →+* ℂ) :
    let corr := waveShear π T
    let new := op * corr.map (C : F →+* MvPolynomial V F) + lift.map C
    (((new.map (eval y)).map τ - (op.map (eval y)).map τ).rank:ℝ) ≤
      1*(R^30)⁻¹*Fintype.card X := by
  intro corr new
  rw [one_mul, mul_comm ((R^30)⁻¹), ← div_eq_mul_inv, le_div_iff₀ (pow_pos hR 30)]
  exact (physicalCorrectionFee hR T U π ht hu hd lift hl op (τ.comp (eval y))).2 hc

end Q484.HeightGrid
