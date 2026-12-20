import Q484.SignedFull.ActualTailNodeScale
import Q484.HeightFull.ReceiveSignedSite
import Q484.Tensor.Joint
import Q484.HeightGrid.MassBounds

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.ReceivingFull Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 1500000
variable {F V W S Y : Type} [Field F] [CharZero F]

theorem gridRawCoeff (τ : F →ₐ[ℚ] ℂ) (op : W → S → Matrix Y Y (MvPolynomial V F))
    {L D : ℕ} (hL : 1 ≤ L) {C B : ℝ}
    (hd : ∀ v q a b, (op v q a b).totalDegree ≤ D)
    (hc : ∀ v q a b e, e ∈ (op v q a b).support → ‖τ ((op v q a b).coeff e)‖ ≤ C)
    (hb : ∀ v q a b, ((op v q a b).support.card : ℝ) * (C * (L:ℝ)^D) ≤ B) :
    ∀ v (i : V → Fin L) q a b, ‖τ (eval (fun j => gridNode F (i j)) (op v q a b))‖ ≤ B := by
  intro v i q a b
  exact (nodeMass_bound τ L _ i).trans
    ((nodeMass_le τ L hL _ (hd v q a b) (hc v q a b)).trans (hb v q a b))

theorem gridRawChartCoeff [Fintype V] [DecidableEq V] {I J : Type}
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    (τ : F →ₐ[ℚ] ℂ) (op : W → S → Matrix Y Y (MvPolynomial V F))
    {L D : ℕ} {P R c E : ℝ}
    (hp : 1 ≤ P) (hr : 5 ≤ R) (hD : (D:ℝ) ≤ P*R)
    (hdim : (Fintype.card V:ℝ) ≤ R) (hc : 0 ≤ c) (he : c+4 ≤ E)
    (hs : (scale:ℝ) ≤ (2:ℝ)^(R^c)) (hl : (L:ℝ) ≤ (2:ℝ)^(R^c))
    (hd : ∀ v q a b, (op v q a b).totalDegree ≤ D)
    (hcoef : ∀ v q a b e, e ∈ (op v q a b).support →
      ‖τ ((op v q a b).coeff e)‖ ≤ (2:ℝ)^(P*R^(E-1))) :
    ∀ v (i : MarkParam I J → Fin L) q a b,
      ‖τ (eval (fun j => gridNode F (i j))
        (chartSubstitution row col scale idx (op v q a b)))‖ ≤ (2:ℝ)^(P*R^E) := by
  intro v i q a b
  rw [signedSite_eval]
  have hx (j : V) : |(signedSite row col scale idx i j : ℝ)| ≤
      ((1 + scale*(L+L*L+L*L) : ℕ):ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact Nat.cast_le.mpr ((signedSite_size row col scale idx i j).trans (Nat.le_add_left _ _))
  obtain ⟨h₁,h₂⟩ := actual_tail_node_scale_bound P R c E D (Fintype.card V) scale L hp hr hD hdim hc he hs hl
  have hP : 1 ≤ P*R^(E-1) := one_le_mul_of_one_le_of_one_le hp
    (Real.one_le_rpow (by linarith) (by linarith))
  have fee := Q484.Signed.tail_node_prices P R E ((2:ℝ)^(P*R^(E-1))) 0 D (Fintype.card V)
    scale L (by linarith) hP le_rfl (by positivity) h₁ h₂
  rw [add_zero] at fee
  exact (sample_joint_arch τ.toRingHom (op v q a b) (signedSite row col scale idx i)
    (show 0 ≤ (2:ℝ)^(P*R^(E-1)) by positivity) (by simp; positivity) hx
    (hcoef v q a b) (hd v q a b)).trans fee

#print axioms gridRawCoeff
#print axioms gridRawChartCoeff
end Q484.Signed.Direct
