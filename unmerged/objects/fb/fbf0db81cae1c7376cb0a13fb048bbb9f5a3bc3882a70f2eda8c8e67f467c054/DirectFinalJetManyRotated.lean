import Q484.SignedFull.DirectFinalJetManyTarget
import Q484.SignedFull.DirectFinalJetSignedPoint
import Q484.CrystalFull.JetManyFramesForty

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.JointCrystal MvPolynomial
open Q484.Mixed Q484.Local Q484.Smooth Q484.Arch Matrix Q484.Criterion Q484.Tensor Q484.Readout
variable {ι I J₀ C₀ F K Y : Type} [Field F] [NormedField K] [DecidableEq (Col I J₀)] [CharZero K]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [Fintype (Col I J₀)] [DecidableEq Y] {n : ℕ}
set_option maxHeartbeats 2400000

theorem finalJetMany_rotated [DecidableEq C₀] {N : ℕ} (φ : F →+* K) (J : ℕ)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀)
    (marks : MarkIndex I J₀ → K) (U : C₀ → Frame K)
    (node : ManyNode C₀ N) (fp fa : K) (hu : ∀ s, (U s).det = 1) (shift : ℕ)
    (c : ι → C₀) (hc : ∀ i, c i = (label i).elim curve (fun _ => u₀))
    (A : C₀ → Polynomial F) (z : Y → ι × Fin 3 → F) (x : Y → ι × Fin 3 → K)
    (hx : ∀ y t, x y t = φ (z y t))
    (ξ : ι → Fin n → Fin 2 → K) (hξ : ∀ i j, ξ i j = finalSourceVector n₀ marks (label i) (e j))
    (Q : MvPolynomial (ι × Fin 3) F)
    (S : Y → ι × Fin 3 → MvPowerSeries (Fin n) K) (f : MvPolynomial (ι × Fin 3) F)
    (P : ℝ) (i j : JetIndex n J × Y) :
    let B := fun s => (U s)⁻¹
    let T := fun y => jetPointFamily (x y) (fun i => φ ((A (c i)).eval 0)/2)
      (fun i j => U (c i) *ᵥ (manyNodeMatrix K node (c i) *ᵥ ξ i j))
    let source := productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (S y) (MvPolynomial.map φ f)))
    let target := productJet J (fun y k => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e
      (fun i => (A (c i)).eval 0/2) (z y) Q k)
    ‖source i j - productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (T y) (MvPolynomial.map φ Q))) i j‖ ≤ (2:ℝ)^(-40*P) →
    ‖source i j - eval₂Hom φ (finalJetSignedPoint shift marks B node fp fa)
      (rename signedSlot (finalJetTranslate shift (target i j)))‖ ≤ (2:ℝ)^(-40*P) := by
  intro B T source target h
  have hb (s) : (B s).det = 1 := by simp [B,det_nonsing_inv,hu]
  rw [finalJetSigned_point_eval (L:=shift) φ marks B node fp fa hb]
  have he := finalJetMany_target φ J curve u₀ n₀ row col χ q₀ label e marks
    (fun s => (B s)⁻¹ * manyNodeMatrix K node s) c hc A z x hx ξ hξ Q
  have hij := congrArg (fun M => M i j) he
  change eval₂Hom φ (manyEntries marks (fun s => (B s)⁻¹ * manyNodeMatrix K node s)) (target i j) = _ at hij
  rw [hij]
  have hB (s) : (B s)⁻¹ = U s := by
    have h1 : B s * U s = 1 := Matrix.nonsing_inv_mul _ (by rw [hu]; exact isUnit_one)
    calc
      (B s)⁻¹ = (B s)⁻¹ * (B s * U s) := by rw [h1, Matrix.mul_one]
      _ = U s := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (by rw [hb]; exact isUnit_one),Matrix.one_mul]
  have hdir : (fun i j => ((B (c i))⁻¹ * manyNodeMatrix K node (c i)) *ᵥ ξ i j) =
      fun i j => U (c i) *ᵥ (manyNodeMatrix K node (c i) *ᵥ ξ i j) := by
    funext t l
    rw [hB, Matrix.mulVec_mulVec]
  rw [hdir]
  exact h

#print axioms finalJetMany_rotated
end Q484.Signed.Direct
