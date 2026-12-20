import Q484.HeightComplex.FrameSum

namespace Q484.Height.MarkedProjection
open MvPolynomial
noncomputable section
set_option maxHeartbeats 1200000
variable {I L : Type} {K : I → Type} [Field L]

def frameManyW (g₂ : I → L) (Y : ∀ i, K i → L) (a : Frame K L) :
    Unit × P K → MvPolynomial (Unit × P K) L
  | (_,none) => 0
  | (_,some (.inl _)) => C a.scalar
  | (_,some (.inr (.inl (i,r)))) =>
      ![C (a.t i) + X (w K i) * C (a.z i),
        X (w' K i) * C (a.z i),
        (C 6 * X (w K i)^2 - C (g₂ i / 2)) * C (a.z i)] r
  | (_,some (.inr (.inr (⟨i,j⟩,r)))) =>
      ![-X (w' K i) * C (a.z i) * X (inv K i j)^2,
        X (y K i j) * yFactor a Y i j,
        -X (yinv K i j) * yFactor a Y i j] r

def frameManyValue (g₂ : I → L) (Y : ∀ i, K i → L) (a : Frame K L) (v : Unit × P K → L) :
    Unit × P K → L
  | (_,none) => 0
  | (_,some (.inl _)) => a.scalar
  | (_,some (.inr (.inl (i,r)))) =>
      ![a.t i + v (w K i) * a.z i,
        v (w' K i) * a.z i,
        (6 * v (w K i)^2 - g₂ i / 2) * a.z i] r
  | (_,some (.inr (.inr (⟨i,j⟩,r)))) =>
      let D := a.alpha i j + (v (w' K i) - Y i j) / 2 * v (inv K i j) * a.z i
      ![-v (w' K i) * a.z i * v (inv K i j)^2,
        v (y K i j) * D, -v (yinv K i j) * D] r

theorem frameManyW_eval {F : Type} [Field F] (τ : L →+* F) (g₂ : I → L) (Y : ∀ i, K i → L)
    (a : Frame K L) (v : Unit × P K → F) (j : Unit × P K) :
    eval v (MvPolynomial.map τ (frameManyW g₂ Y a j)) =
      frameManyValue (fun i => τ (g₂ i)) (fun i j => τ (Y i j)) (a.map τ) v j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyW,frameManyValue]
  · simp [frameManyW,frameManyValue,Frame.map]
  · fin_cases r <;> simp [frameManyW,frameManyValue,Frame.map,map_ofNat]
  · fin_cases r <;> simp [frameManyW,frameManyValue,Frame.map,yFactor,div_eq_mul_inv,map_ofNat]

variable {F : Type} [Field F] {d : ℕ}
theorem frameManyValue_sum (g₂ : I → F) (Y : ∀ i, K i → F) (a : Fin d → Frame K F)
    (z : Fin d → F) (v : Unit × P K → F) (j : Unit × P K) :
    frameManyValue g₂ Y (frameSum a z) v j = ∑ i, z i * frameManyValue g₂ Y (a i) v j := by
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simp [frameManyValue]
  · simp [frameManyValue,frameSum]
  · fin_cases r <;> simp [frameManyValue,frameSum,Finset.mul_sum,Finset.sum_mul,
      mul_add,Finset.sum_add_distrib,mul_assoc,mul_comm,mul_left_comm]
  · fin_cases r <;> simp [frameManyValue,frameSum,Finset.mul_sum,Finset.sum_mul,
      mul_add,Finset.sum_add_distrib,mul_assoc,mul_comm,mul_left_comm]

theorem frameManyW_sum (τ : L →+* F) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (z : Fin d → F) (v : Unit × P K → F) (j : Unit × P K) :
    frameManyValue (fun i => τ (g₂ i)) (fun i k => τ (Y i k)) (frameSum (fun i => (a i).map τ) z) v j =
      ∑ i, z i * eval v (MvPolynomial.map τ (frameManyW g₂ Y (a i) j)) := by
  simp only [frameManyValue_sum,frameManyW_eval]

#print axioms frameManyW_sum
end
end Q484.Height.MarkedProjection
