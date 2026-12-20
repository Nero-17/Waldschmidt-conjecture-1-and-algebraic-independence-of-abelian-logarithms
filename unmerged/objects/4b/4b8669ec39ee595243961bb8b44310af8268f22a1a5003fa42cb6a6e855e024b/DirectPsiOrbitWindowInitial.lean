import Q484.SignedFull.DirectPsiManyGeneratorPoint
import Q484.SignedFull.DirectPsiShift
import Q484.HeightDisk.YSeries
import Q484.Quant.Loss

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.Upper Q484.Height
open scoped Classical
variable {I F K : Type} [LinearOrder I] [Field F] [NumberField F]
    [NormedField K] [CharZero K] [IsUltrametricDist K]
    {B₀ : PsiAxis I → Type} [∀ i, AddCommGroup (B₀ i)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N]
set_option maxHeartbeats 2800000

theorem psiOrbitWindowInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (hN : ¬ p ∣ N)
    (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F)
    (root : ZMod N → F)
    (hc : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (y : Multiplicative (Fin d → ZMod N)) {L : Type} [NormedField L]
    (τ : K →+* L) (hτ : ∀ t, ‖τ t‖ = ‖t‖) (c : I → F)
    (hdepth : ∀ i, ‖(τ.comp σ) (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
    (hne : ∀ i, (τ.comp σ) (c i) ≠ 0) :
    let x := chosenManyGeneratorPoint e β coord root y
    (∀ a, ‖(τ.comp σ) (x (.inl a))‖ ≤ 1) ∧
    (∀ i r, ‖(τ.comp σ) (x (.inr (.inl (.inr i,r))))‖ ≤ (p:ℝ)^6) ∧
    (∀ i, (p:ℝ)^12 ≤ ‖(τ.comp σ) ((c i)⁻¹)‖) := by
  intro x
  have hn : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hN)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [RingHom.comp_apply,hτ]
    simp only [x,chosenManyGeneratorPoint,map_div₀,map_natCast,norm_div,hn,div_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  · intro i r
    rw [RingHom.comp_apply,hτ]
    have h : ‖σ (((12*N^4:ℕ):F)*x (.inr (.inl (.inr i,r))))‖ ≤ 1 :=
      Q484.Quant.integral_norm_le_one (IsIntegral.map σ.toIntAlgHom
        (hc (.inr i) _ (chosenManyGeneratorKilled β (y.toAdd ∘ e.symm) (.inr i)) r))
    rw [map_mul,map_natCast,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_mul,norm_pow,hn,
      one_pow,mul_one,Nat.cast_ofNat,← norm_mul] at h
    have h' := norm_b₂_div_twelve p _ h
    rw [mul_comm (12:K),mul_div_cancel_right₀ _ (by norm_num : (12:K) ≠ 0)] at h'
    exact h'.trans (pow_le_pow_right₀ hp1 (by decide))
  · intro i
    rw [map_inv₀,norm_inv]
    have hi := (inv_le_inv₀ (inv_pos.mpr (show 0 < (p:ℝ)^25 by positivity))
      (norm_pos_iff.mpr (hne i))).mpr (hdepth i)
    rw [inv_inv] at hi
    exact (pow_le_pow_right₀ hp1 (show 12 ≤ 25 by decide)).trans hi
#print axioms psiOrbitWindowInitial
end Q484.Signed.Direct
