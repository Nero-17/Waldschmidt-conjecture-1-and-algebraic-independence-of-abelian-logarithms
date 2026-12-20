import Q484.CrystalFull.LiftField

namespace Q484.CrystalFull
open Polynomial IsLocalRing

set_option maxHeartbeats 1300000 in
theorem deuring72_legendre_root {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (B : ValuationSubring K) (j : B) :
    ∃ t : B, 256 * (t^2 - t + 1)^3 = j * t^2 * (t-1)^2 := by
  let P : Polynomial K := 256 * (X^2 - X + 1)^3 - C (j : K) * X^2 * (X-1)^2
  have hd : P.degree ≠ 0 := by
    intro h
    have eq := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by
      simp [Polynomial.natDegree,h])
    have ec (x : K) : P.eval x = P.eval 0 := by rw [eq,eval_C,eval_C]
    have e := ec 2
    have f := ec 3
    simp [P] at e f
    have bad : (1 : K) = 0 := by
      linear_combination (9 * e - f) / (-27648)
    exact one_ne_zero bad
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P hd
  have he : 256 * (x^2 - x + 1)^3 = (j : K) * x^2 * (x-1)^2 := by
    simpa [P,IsRoot,sub_eq_zero] using hx
  have co : ((256 : B) : K) = 256 := map_ofNat B.toSubring.subtype 256
  rcases B.mem_or_inv_mem x with h|h
  · exact ⟨⟨x,h⟩,Subtype.ext (by simpa [co] using he)⟩
  have hn : x ≠ 0 := by intro hz; rw [hz] at he; norm_num at he
  have hi : 256 * (x⁻¹^2 - x⁻¹ + 1)^3 = (j : K) * x⁻¹^2 * (x⁻¹-1)^2 := by
    field_simp
    linear_combination he
  exact ⟨⟨x⁻¹,h⟩,Subtype.ext (by simpa [co] using hi)⟩

end Q484.CrystalFull


