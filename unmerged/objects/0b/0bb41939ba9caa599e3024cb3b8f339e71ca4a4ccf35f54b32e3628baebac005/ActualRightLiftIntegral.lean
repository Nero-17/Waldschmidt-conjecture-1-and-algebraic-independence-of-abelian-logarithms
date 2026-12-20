import Q484.SignedFull.RightLiftSite
import Q484.SignedFull.LiftBoundIntegral
import Q484.MixedFull.RightNodes

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare Q484.Local Q484.Mixed IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {I J V X F Ξ W : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))

theorem actual_right_lift_integral (p : ℕ) [Fact p.Prime] (K : W → Type)
    [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    [∀ v, NormedAlgebra ℚ_[p] (K v)]
    (σ : ∀ v, F →+* K v) (x : ∀ v, MarkParam I J → K v)
    (prime : W → HeightOneSpectrum (𝓞 F))
    (compat : ∀ v a, ‖σ v a‖ ≤ 1 → (prime v).valuation F a ≤ 1)
    (dense : ∀ v, DenseRange (σ v)) (fw : complexBallApproximation F)
    (op : W → Ξ → Matrix X X (MvPolynomial V F))
    (A : Ξ → Matrix X X F) (R : Matrix X X F) (corr : W → Matrix X X F)
    (Dstar : ∀ v, Ξ → Matrix X X (K v)) (deleted : ℕ)
    (H P : ℝ) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hu : ∀ v z, ((A z).map (σ v) - Dstar v z).rank ≤ deleted)
    (hL : ∀ v z i j, ‖σ v ((A z * R) i j)‖ ≤ (2:ℝ)^H) :
    let D := fun v z => (op v z).map (fun f => eval (x v)
      (MvPolynomial.map (σ v) (chartSubstitution row col scale idx f)))
    let E := fun v z => (A z * R).map (σ v) - Dstar v z + D v z * (1 - (corr v).map (σ v))
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    (∀ v z i j, ‖Dstar v z i j - D v z i j‖ ≤ (2:ℝ)^(-40*P)) →
    (∀ v z i j, ‖(D v z * (corr v).map (σ v)) i j‖ ≤ (2:ℝ)^H) →
    ∃ lift : W → Ξ → Matrix X X F,
      (∀ v z i j, ∃ t : 𝓞 F, ((p^(2*e):ℕ):F) * lift v z i j = algebraMap (𝓞 F) F t) ∧
      jointEnvelope (K := F) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (e:ℝ) * Real.log p + Real.log (max 1 ((Fintype.card X : ℝ) *
          (Real.exp (ballThreshold F) * (p:ℝ)^m / (p:ℝ)^e)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (E v z).rank ∧
        (E v z).rank ≤ deleted + (1 - R).rank + (1 - corr v).rank) ∧
      (∀ v z i j, ‖E v z i j - σ v (lift v z i j)‖ ≤ (2:ℝ)^(-40*P)) ∧
      ∀ v z i j,
        let raw := op v z * (corr v).map (C : F →+* MvPolynomial V F) + (lift v z).map C
        localPair ((2:ℝ)^H) ((2:ℝ)^(-40*P)) (σ v ((A z * R) i j))
          (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (raw i j)))) := by
  intro D E e m ht hc
  have hs : (2:ℝ)^(-40*P) ≤ (2:ℝ)^H :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hE (s : W × Ξ) : ∀ i j, ‖E s.1 s.2 i j‖ ≤ (2:ℝ)^H :=
    correction_size (fun _ _ => IsUltrametricDist.norm_add_le_max _ _)
      ((A s.2 * R).map (σ s.1)) (Dstar s.1 s.2) (D s.1 s.2) ((corr s.1).map (σ s.1))
      _ (hL s.1 s.2) (hc s.1 s.2) (fun i j => (ht s.1 s.2 i j).trans hs)
  let _ : ∀ v, Algebra F (K v) := fun v => (σ v).toAlgebra
  obtain ⟨L,hden,hr,hl,_,hj⟩ := liftBoundIntegral (F := F) p (fun s : W × Ξ => K s.1)
    (fun s => prime s.1) (fun s => compat s.1) (fun s => dense s.1)
    fw H P hH (fun s => E s.1 s.2) hE
  refine ⟨fun v z => L (v,z), fun v z => hden (v,z), ?_, ?_, fun v z => hl (v,z), ?_⟩
  · refine hj.mono ?_ le_rfl
    rintro t ⟨v,z,i,j,rfl⟩
    exact ⟨(v,z),i,j,rfl⟩
  · intro v z
    exact ⟨(Q484.General.rank_map_lower (σ v) (L (v,z))).trans (hr (v,z)),
      whole_both_rank (σ v) (Equiv.refl X) (A z) R (corr v) (Dstar v z) (D v z) deleted (hu v z)⟩
  · intro v
    have pair := right_lift_site row col scale idx (σ v)
      (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) (x v) (op v)
      (fun z => A z * R) (Dstar v) (corr v) (fun z => L (v,z))
      hs hs (hL v) (ht v) (fun z => hl (v,z))
    simpa only [max_self] using pair

#print axioms actual_right_lift_integral

theorem actual_right_node_rank (op : Matrix X X (MvPolynomial V F))
    (R corr lift : Matrix X X F) (deleted : ℕ)
    (hr : lift.rank ≤ deleted + (1 - R).rank + (1 - corr).rank)
    {T : Type} [Field T] (τ : MvPolynomial V F →+* T) :
    ((op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ - op.map τ).rank ≤
      deleted + (1 - R).rank + 2 * (1 - corr).rank := by
  let σ := τ.comp (C : F →+* MvPolynomial V F)
  have he : (op * corr.map (C : F →+* MvPolynomial V F) + lift.map C).map τ =
      op.map τ * corr.map σ + lift.map σ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_mul,
      map_sum, σ, RingHom.comp_apply]
  rw [he]
  have h := whole_error_rank σ (Equiv.refl X) lift corr 0 (-(op.map τ))
  rw [sub_zero, neg_mul, mul_sub, mul_one] at h
  have heq : op.map τ * corr.map σ + lift.map σ - op.map τ =
      lift.map σ + -(op.map τ - op.map τ * corr.map σ) := by abel
  rw [heq]
  exact h.trans ((Nat.add_le_add ((wave_rank_scalar σ lift).trans hr) le_rfl).trans (by omega))

#print axioms actual_right_node_rank
end Q484.HeightGrid


