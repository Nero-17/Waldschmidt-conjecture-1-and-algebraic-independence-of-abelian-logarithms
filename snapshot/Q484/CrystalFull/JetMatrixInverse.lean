import Q484.JointCrystal.JetTransport
import Q484.JointCrystal.JetCentral

namespace Q484.CrystalFull
open Matrix Q484.Crystal Q484.JointCrystal
noncomputable section
variable {ι κ K : Type} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

theorem jetMatrix_inverse (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) (h : B.det ≠ 0) :
    (jetMatrix B m c)⁻¹ =
      jetMatrix 1 0 (-c) * (jetMatrix 1 (-m) 0 * pureJet ι κ B⁻¹) := by
  have e : jetMatrix B m c = pureJet ι κ B * jetMatrix 1 m c := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    simp only [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec]
    funext s
    cases s <;> simp [jetMap]
  have hc : jetMatrix 1 m c * jetMatrix 1 0 (-c) = jetMatrix 1 m 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec]
    have ht (x : Col ι κ → K) : logPart (jetMap 1 0 (-c) x) = logPart x := by
      funext a
      simp [logPart, jetMap]
    have center (x : Col ι κ → K) (j : κ) :
        jetMap 1 m c (jetMap 1 0 (-c) x) (.center j) = jetMap 1 m 0 x (.center j) := by
      change jetMap 1 0 (-c) x (.center j) + c (logPart (jetMap 1 0 (-c) x)) j +
        jetMap 1 0 (-c) x .scalar * m (.inr j) = _
      rw [ht]
      simp [jetMap]
    funext s
    cases s with
    | center j => exact center _ j
    | _ => simp [jetMap]
  have hm : jetMatrix 1 m 0 * jetMatrix 1 (-m) 0 = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    simp only [jetMatrix, LinearMap.toMatrix'_mulVec]
    funext s
    cases s <;> simp [jetMap]
  have ho : pureJet ι κ (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [pureJet, jetMatrix, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
    funext s
    cases s <;> simp [jetMap]
  apply Matrix.inv_eq_right_inv
  rw [e, mul_assoc, ← mul_assoc (jetMatrix 1 m c), hc, ← mul_assoc (jetMatrix 1 m 0),
    hm, one_mul, ← pureJet_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), ho]

end
end Q484.CrystalFull
