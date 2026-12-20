import Q484.Crystal.DefectCovariance

namespace Q484.JointCrystal
open Q484.Crystal
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {K α ι G : Type} [Field K] [CharZero K] [DecidableEq α] [Group G] [MulAction G α]
    (σ : G → K ≃ₐ[ℚ] K) (M : α → ι → Matrix (Fin 2) (Fin 2) K)

theorem cmReferenceTransport
    (h : ∀ (g : G) (x : α), ∃ (A D : Matrix (Fin 2) (Fin 2) (algebraicClosure ℚ K))
      (n : ℕ), n ≠ 0 ∧ A * D = (n : algebraicClosure ℚ K) • 1 ∧
      ∀ j, ∃ l, (algebraMap (algebraicClosure ℚ K) K).mapMatrix A * (M x j).map (σ g) =
        M (g • x) l * (algebraMap (algebraicClosure ℚ K) K).mapMatrix A) :
    periodCovariant σ M := by
  intro g x j
  obtain ⟨A,D,n,hn,dual,act⟩ := h g x
  have hd := congrArg Matrix.det dual
  rw [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] at hd
  have hu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    intro hz
    rw [hz,zero_mul] at hd
    exact (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)) hd.symm
  obtain ⟨l,hl⟩ := act j
  exact ⟨l,hu.unit,hu.unit,hl⟩

#print axioms cmReferenceTransport
end Q484.JointCrystal
