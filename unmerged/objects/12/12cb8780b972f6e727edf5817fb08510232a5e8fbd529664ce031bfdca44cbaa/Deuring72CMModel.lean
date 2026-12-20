import Q484.CrystalFull.Deuring72CMRoot

namespace Q484.CrystalFull
open IsLocalRing
set_option maxHeartbeats 1300000 in
theorem deuring72_good_cm_model {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (B : ValuationSubring K) (j : B) (two : IsUnit (2 : B)) :
    ∃ W : WeierstrassCurve B, W.IsElliptic ∧ W.c₄^3 = j * W.Δ := by
  obtain ⟨t,h⟩ := deuring72_legendre_root B j
  have h₂ : (2 : ResidueField B) ≠ 0 := by simpa only [map_ofNat] using (two.map (residue B)).ne_zero
  have hu : (256 : ResidueField B) ≠ 0 := by
    rw [show (256 : ResidueField B) = 2^8 by norm_num]
    exact pow_ne_zero _ h₂
  have eq := congrArg (residue B) h
  simp only [map_mul,map_pow,map_sub,map_add,map_one,map_ofNat] at eq
  have ht : IsUnit t := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro hz
    apply hu
    simpa [hz] using eq
  have hs : IsUnit (t-1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub,map_one,sub_ne_zero]
    intro hz
    apply hu
    simpa [hz] using eq
  let W : WeierstrassCurve B := ⟨0,-(1+t),0,t,0⟩
  have hd : W.Δ = 2^4 * t^2 * (t-1)^2 := by
    simp only [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hc : W.c₄ = 16 * (t^2-t+1) := by
    simp only [W,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  refine ⟨W,⟨hd.symm ▸ ((two.pow 4).mul (ht.pow 2)).mul (hs.pow 2)⟩,?_⟩
  rw [hd,hc]
  linear_combination 16 * h

end Q484.CrystalFull

