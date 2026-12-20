import Q484.JointCrystal.ManyArithmeticFinalSlot

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Criterion Q484.Tensor Q484.Readout

variable (I J S : Type) [Fintype I] [Fintype J] [Fintype S]

theorem chosenSignedCard :
    Fintype.card (SignedSlot I J S) =
      2 * Fintype.card I + Fintype.card J + 4 * Fintype.card S + 5 := by
  simp [SignedSlot, MarkIndex, Letter, Slots]
  <;> ring

theorem chosenSignedCount {m r t k n d : ℕ} (hm : 2 ≤ m) (ht : t ≤ m^r)
    (hk : k ≤ m^r) (hn : n ≤ m^r) (hd : d ≤ m^r) :
    t*((0+1)*(1+2*k+n*d))+1 ≤ m^(3*r+3) ∧
    Fintype.card (SignedSlot I J S) ≤
      2 * Fintype.card I + Fintype.card J + 4 * Fintype.card S + 5 := by
  refine ⟨?_, (chosenSignedCard I J S).le⟩
  have h : 1 ≤ m^r := Nat.one_le_pow r m (by omega)
  have h₂ : m^r ≤ (m^r)^2 := by nlinarith
  have h₃ : 1 ≤ (m^r)^3 := Nat.one_le_pow 3 (m^r) h
  have hc : 5 ≤ m^3 := by
    exact le_trans (by decide : 5 ≤ (2:ℕ)^3) (Nat.pow_le_pow_left hm 3)
  calc
    _ ≤ m^r * (4 * (m^r)^2) + 1 := by
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul ht
      have hnd := Nat.mul_le_mul hn hd
      nlinarith
    _ ≤ (m^r)^3 * 5 := by nlinarith
    _ ≤ (m^r)^3 * m^3 := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [pow_add, Nat.mul_comm 3 r, pow_mul]

#print axioms chosenSignedCard
#print axioms chosenSignedCount
end Q484.JointCrystal

