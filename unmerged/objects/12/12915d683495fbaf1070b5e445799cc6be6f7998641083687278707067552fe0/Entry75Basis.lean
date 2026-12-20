import Q484.Crystal.KatzOrbit
import Q484.Signed.CMCommon

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial
variable {F K : Type} [Field F] [Field K] [Algebra F K]
local notation "M₂" => Matrix (Fin 2) (Fin 2)
private abbrev coords75 (T : M₂ K) := fun ij : Fin 2 × Fin 2 => T ij.1 ij.2

private theorem pull75 (A B : M₂ F) (p : MvPolynomial (Fin 2 × Fin 2) F) :
    ∃ q : MvPolynomial (Fin 2 × Fin 2) F, ∀ T : M₂ K,
      aeval (coords75 T) q = aeval (coords75
        ((algebraMap F K).mapMatrix A * T * (algebraMap F K).mapMatrix B)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, fun T => by simp⟩
  | add _ _ h k =>
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨p+q, fun T => by rw [map_add,map_add,hp,hq]⟩
  | mul_X _ ij h =>
    obtain ⟨p,hp⟩ := h
    refine ⟨p * (∑ j : Fin 2, (∑ i : Fin 2, C (A ij.1 i) * X (i,j)) * C (B j ij.2)), ?_⟩
    intro T
    rw [map_mul,hp,map_mul]
    congr 1
    simp [coords75,Matrix.mul_apply]

theorem entry75Basis (P : (M₂ F)ˣ) (X Y : M₂ K)
    (h : (algebraMap F K).mapMatrix P.val * Y = X * (algebraMap F K).mapMatrix P.val)
    (gen : KatzOrbit F X) : KatzOrbit F Y := by
  let A := (algebraMap F K).mapMatrix P.val
  let B := (algebraMap F K).mapMatrix (↑P⁻¹ : M₂ F)
  have ab : A * B = 1 := by unfold A B; rw [← map_mul,Units.mul_inv,map_one]
  have ba : B * A = 1 := by unfold A B; rw [← map_mul,Units.inv_mul,map_one]
  change A * Y = X * A at h
  have tr (T : M₂ K) : (A * T * B).trace = T.trace := by
    rw [Matrix.trace_mul_comm _ B,← mul_assoc,ba,one_mul]
  have dt (T : M₂ K) : (A * T * B).det = T.det := by
    rw [Matrix.det_mul,Matrix.det_mul,mul_comm _ B.det,← mul_assoc,
      ← Matrix.det_mul,ba,Matrix.det_one,one_mul]
  have xy : A * Y * B = X := by rw [h,mul_assoc,ab,mul_one]
  intro p hp T ht hd
  obtain ⟨q,hq⟩ := pull75 (K := K) (↑P⁻¹) P.val p
  change ∀ V : M₂ K, aeval (coords75 V) q = aeval (coords75 (B * V * A)) p at hq
  have back (V : M₂ K) : B * (A * V * B) * A = V := by
    rw [← mul_assoc,← mul_assoc,ba,one_mul,mul_assoc,ba,mul_one]
  have result := gen q (by rw [hq,← xy,back]; exact hp) (A*T*B)
    (by rw [← xy,tr,tr,ht]) (by rw [← xy,dt,dt,hd])
  rw [hq,back] at result
  exact result

theorem entry75BasisMarks {ι : Type} (P : (M₂ F)ˣ) (X Y : M₂ K)
    (h : (algebraMap F K).mapMatrix P.val * Y = X * (algebraMap F K).mapMatrix P.val)
    (m : ι → K) (ind : AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => X ij.1 ij.2)) m) :
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range fun ij : Fin 2 × Fin 2 => Y ij.1 ij.2)) m := by
  rw [Q484.Signed.cmCommon P P Y X h]
  exact ind

#print axioms entry75Basis
#print axioms entry75BasisMarks
end Q484.JointCrystal
