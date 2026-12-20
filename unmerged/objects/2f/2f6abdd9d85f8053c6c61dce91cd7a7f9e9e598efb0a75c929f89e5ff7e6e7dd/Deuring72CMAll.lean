import Q484.CrystalFull.Deuring72CMCube
import Q484.CrystalFull.Deuring72CMModel

namespace Q484.CrystalFull
open IsLocalRing

set_option maxHeartbeats 1000000 in
theorem deuring72_all_good_models {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (B : ValuationSubring K) (j : B) :
    ∃ W : WeierstrassCurve B, W.IsElliptic ∧ W.c₄^3 = j * W.Δ := by
  by_cases two : IsUnit (2 : B)
  · exact deuring72_good_cm_model B j two
  have h₂ : (2 : ResidueField B) = 0 := by
    by_contra hn
    apply two
    apply (residue_ne_zero_iff_isUnit _).mp
    simpa only [map_ofNat] using hn
  obtain ⟨a,h⟩ := deuring72_cube_root B j
  have hd : IsUnit (a^3-27) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub,map_pow,map_ofNat,sub_ne_zero]
    intro hz
    have e := congrArg (residue B) h
    simp only [map_mul,map_pow,map_sub,map_ofNat,hz] at e
    have e₂ : (27 : ResidueField B) = 1 := by linear_combination 13 * h₂
    have e₃ : (24 : ResidueField B) = 0 := by linear_combination 12 * h₂
    simp [e₂,e₃] at e
  let W : WeierstrassCurve B := ⟨a,0,1,0,0⟩
  have d : W.Δ = a^3-27 := by
    simp only [W,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have c : W.c₄ = a * (a^3-24) := by
    simp only [W,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    ring
  refine ⟨W,⟨by rw [d]; exact hd⟩,?_⟩
  rw [c,d,mul_pow]
  exact h

end Q484.CrystalFull

