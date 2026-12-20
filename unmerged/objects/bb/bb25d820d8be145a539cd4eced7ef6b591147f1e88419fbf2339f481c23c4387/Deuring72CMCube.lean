import Q484.CrystalFull.LiftField

namespace Q484.CrystalFull
open Polynomial IsLocalRing

set_option maxHeartbeats 1500000 in
theorem deuring72_cube_root {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (B : ValuationSubring K) (j : B) :
    ∃ a : B, a^3 * (a^3-24)^3 = j * (a^3-27) := by
  let P : Polynomial K := X * (X-24)^3 - C (j : K) * (X-27)
  have hd : P.degree ≠ 0 := by
    intro h
    have eq := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by
      simp [Polynomial.natDegree,h])
    have ec (x : K) : P.eval x = P.eval 0 := by rw [eq,eval_C,eval_C]
    have e := ec 24
    have f := ec 27
    simp [P] at e f
    have bad : (5832 : K) = 0 := by linear_combination 8 * f - 9 * e
    norm_num at bad
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hd
  have he : x * (x-24)^3 = (j : K) * (x-27) := by
    simpa [P,IsRoot,sub_eq_zero] using hx
  have co : ((24 : B) : K) = 24 := map_ofNat B.toSubring.subtype 24
  have cp : ((27 : B) : K) = 27 := map_ofNat B.toSubring.subtype 27
  have hm : x ∈ B := by
    rcases B.mem_or_inv_mem x with h|h
    · exact h
    by_cases hz : x = 0
    · rw [hz]; exact B.zero_mem
    let y : B := ⟨x⁻¹,h⟩
    have aux : x = ((3 * 24 - 3 * 24^2 * y + 24^3 * y^2 + j * y^2 - 27*j*y^3 : B) : K) := by
      have c3 : ((3 : B) : K) = 3 := map_ofNat B.toSubring.subtype 3
      simp [co,cp,c3,y]
      field_simp
      linear_combination he
    rw [aux]
    exact Subtype.property _
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < (3 : ℕ))
  have am : a ∈ B := by
    rcases B.mem_or_inv_mem a with h|h
    · exact h
    by_cases hz : a = 0
    · rw [hz]; exact B.zero_mem
    have eq : a = x * (a⁻¹)^2 := by rw [← ha]; field_simp
    rw [eq]
    exact B.toSubring.mul_mem hm (B.toSubring.pow_mem h 2)
  refine ⟨⟨a,am⟩,Subtype.ext ?_⟩
  simpa [co,cp,ha] using he

end Q484.CrystalFull


