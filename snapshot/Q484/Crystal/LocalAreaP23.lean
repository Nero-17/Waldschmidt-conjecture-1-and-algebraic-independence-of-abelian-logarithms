import Q484.Crystal.LocalJ23
import Q484.Crystal.ExceptionNeroCupOrdered23
import Q484.Crystal.LocalConjugate23

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal MulOpposite

variable {K D H : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
  [AddCommGroup H] [Module K H]

noncomputable def localAreaRep23 (p : Dᵐᵒᵖ →+* Module.End K H)
    (g : (K × K) ≃ₗ[K] H) : D →ₐ[ℚ] Frame K := by
  let r := (LinearMap.toMatrixAlgEquiv (cupOrderedBasis23 g)).toAlgHom.toRingHom.comp p
  let f : D →+* Frame K :=
    { toFun := fun t => (r (op t)).transpose
      map_zero' := by simp
      map_one' := by simp
      map_add' := by intros; simp
      map_mul' := by intros; simp [Matrix.transpose_mul] }
  exact { f with
    commutes' := fun q => DFunLike.congr_fun
      (Subsingleton.elim (f.comp (algebraMap ℚ D)) (algebraMap ℚ (Frame K))) q }

theorem localAreaP23 (S : Subfield K) (p : Dᵐᵒᵖ →+* Module.End K H)
    (g : (K × K) ≃ₗ[K] H) (d j : D) (w a : K)
    (hd : localAreaRep23 p g d = !![w,0;0,-w])
    (hj : localAreaRep23 p g j = !![0,a^2;-(a^2)⁻¹,0])
    (hw : w ∈ S) (ha : a^2 ∈ S) {n : ℕ} (l : Fin n × Fin 4) (u v : Fin 2) :
    (cupOrderedBasis23 g).repr (p (op (firstQuotientArrow d j l.2))
      (cupOrderedBasis23 g u)) v ∈ S := by
  have h := localJ23 S (localAreaRep23 p g) d j w a hd hj hw ha l.2 u v
  change (LinearMap.toMatrix (cupOrderedBasis23 g) (cupOrderedBasis23 g)
    (p (op (firstQuotientArrow d j l.2)))) v u ∈ S at h
  rwa [LinearMap.toMatrix_apply] at h

theorem localAreaPChange23 (S : Subfield K) (ρ : D →ₐ[ℚ] Frame K) (d j : D) (w a : K)
    (hd : ρ d = !![w,0;0,-w]) (hj : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (hw : w ∈ S) (ha : a^2 ∈ S) (U : Matrix (Fin 2) (Fin 2) K)
    (hu : ∀ i k, U i k ∈ S) (det : U.det = 1) (i : Fin 4) :
    ∀ r s, (U⁻¹ * ρ (firstQuotientArrow d j i) * U) r s ∈ S :=
  (localConjugate23 S _ U (localJ23 S ρ d j w a hd hj hw ha i) hu det).1

#print axioms localAreaP23
#print axioms localAreaPChange23
end Q484.Crystal.NeroFirstCopy
