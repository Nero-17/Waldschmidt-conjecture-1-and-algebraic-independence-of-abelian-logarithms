import Q484.Crystal.ExceptionNeroFirstCMPlaceModel
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
theorem firstCMShiftNatDivN7 {L : Type} [Field L] [CharZero L] (B : ValuationSubring L)
    [CharP (ResidueField B) 3] (m : ℕ) (hm : ∀ n : ℕ, (3:B)^n ∣ (m:B)) : m = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m = 0
    · exact h
    have h₃ : (3:ResidueField B) = 0 := by simpa using CharP.cast_eq_zero (ResidueField B) 3
    obtain ⟨b,hb⟩ := hm 1
    have hd : 3 ∣ m := by
      apply (CharP.cast_eq_zero_iff (ResidueField B) 3 m).mp
      simpa only [map_natCast,map_mul,map_pow,map_ofNat,h₃,pow_one,zero_mul] using congrArg (residue B) hb
    obtain ⟨k,hk⟩ := hd
    have hk0 : k = 0 := by
      apply ih k (by omega)
      intro n
      obtain ⟨c,hc⟩ := hm (n+1)
      refine ⟨c,mul_left_cancel₀ (show (3:B) ≠ 0 by norm_num) ?_⟩
      rw [hk,Nat.cast_mul,Nat.cast_ofNat,pow_succ',mul_assoc] at hc
      exact hc
    omega
#print axioms firstCMShiftNatDivN7
end Q484.Crystal.NeroFirstCopy
