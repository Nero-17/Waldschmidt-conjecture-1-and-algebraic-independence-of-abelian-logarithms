import Q484.HeightComplex.FrameDerivation

namespace Q484.Height.MarkedProjection
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {I L F : Type} {K : I → Type} [Field L] [Field F] {d : ℕ}

def frameSum (a : Fin d → Frame K F) (z : Fin d → F) : Frame K F :=
  ⟨∑ i, z i * (a i).scalar,fun j => ∑ i, z i * (a i).z j,
    fun j => ∑ i, z i * (a i).t j,fun j k => ∑ i, z i * (a i).alpha j k⟩

theorem frameValue_sum (g₂ : F) (Y : ∀ i, K i → F) (a : Fin d → Frame K F)
    (z : Fin d → F) (v : Unit × P K → F) (j : Unit × P K) :
    frameValue g₂ Y (frameSum a z) v j = ∑ i, z i * frameValue g₂ Y (a i) v j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameValue]
  · simp [frameValue,frameSum]
  · fin_cases r <;> simp [frameValue,frameSum,Finset.mul_sum,Finset.sum_mul,
      mul_add,Finset.sum_add_distrib,mul_assoc,mul_comm,mul_left_comm]
  · fin_cases r <;> simp [frameValue,frameSum,Finset.mul_sum,Finset.sum_mul,
      mul_add,Finset.sum_add_distrib,mul_assoc,mul_comm,mul_left_comm]

theorem frameW_sum (τ : L →+* F) (g₂ : L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (z : Fin d → F) (v : Unit × P K → F) (j : Unit × P K) :
    frameValue (τ g₂) (fun i k => τ (Y i k)) (frameSum (fun i => (a i).map τ) z) v j =
      ∑ i, z i * eval v (MvPolynomial.map τ (frameW g₂ Y (a i) j)) := by
  simp only [frameValue_sum,frameW_eval]

#print axioms frameW_sum
end
end Q484.Height.MarkedProjection
