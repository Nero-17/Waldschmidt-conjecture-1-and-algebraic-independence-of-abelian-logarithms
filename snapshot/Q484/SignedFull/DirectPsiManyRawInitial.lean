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

theorem psiManyRawInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (hN : ¬ p ∣ N)
    (e : Fin d ≃ Col I (PairIndex I))
    (β : ∀ i, killedBy N (B₀ i) ≃+ ZMod N × ZMod N) (coord : ∀ i, B₀ i → Fin 3 → F)
    (root : ZMod N → F) (hroot : ∀ t, root t ^ N = 1)
    (hc : ∀ i (P : B₀ i), N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coord i P r))
    (E : PsiAxis I → WeierstrassCurve F)
    (h1 : ∀ i, IsIntegral ℤ (E i).a₁) (h2 : ∀ i, IsIntegral ℤ (E i).a₂)
    (h3 : ∀ i, IsIntegral ℤ (E i).a₃) (h4 : ∀ i, IsIntegral ℤ (E i).a₄)
    (y : Multiplicative (Fin d → ZMod N)) (X₀ Y₀ b : I → ℕ → K) :
    let x := chosenManyGeneratorPoint e β coord root y
    (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r) →
    ‖σ (x (.inl ()))‖ ≤ 1 ∧ (∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) ∧
    (∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2) ∧ (∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) ∧
    (∀ i, ‖σ ((E i).c₄/12) / 2‖ ≤ ((p:ℝ)^3)^3) ∧
    ∀ j, x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1 := by
  intro x hs
  have hn : ‖(N:K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hN)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have bound (i : I) (r : Fin 3) : ‖![b i 0,X₀ i 0,Y₀ i 0] r‖ ≤ (p:ℝ)^3 := by
    rw [← hs]
    have h : ‖σ (((12*N^4:ℕ):F)*x (directPsiAxis i r))‖ ≤ 1 :=
      Q484.Quant.integral_norm_le_one (IsIntegral.map σ.toIntAlgHom
        (chosenManyGeneratorIntegral e β coord root hroot hc y (directPsiAxis i r)))
    rw [map_mul,map_natCast,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_mul,norm_pow,hn,
      one_pow,mul_one,Nat.cast_ofNat,← norm_mul] at h
    have h' := norm_b₂_div_twelve p _ h
    rw [mul_comm (12:K),mul_div_cancel_right₀ _ (by norm_num : (12:K) ≠ 0)] at h'
    exact h'.trans (pow_le_pow_right₀ hp1 (by decide))
  refine ⟨?_, fun i => bound i 1, fun i => (bound i 2).trans
    (le_self_pow₀ (one_le_pow₀ hp1) (by decide)), fun i => bound i 0, ?_, ?_⟩
  · simp only [x,chosenManyGeneratorPoint,map_div₀,map_natCast,norm_div,hn,div_one]
    exact IsUltrametricDist.norm_natCast_le_one _ _
  · intro i
    have two : IsIntegral ℤ (2:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 2)
    have four : IsIntegral ℤ (4:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 4)
    have n24 : IsIntegral ℤ (24:F) := by simpa using (isIntegral_natCast (R:=ℤ) (B:=F) 24)
    have hb : IsIntegral ℤ (E i).b₂ := ((h1 i).pow 2).add (four.mul (h2 i))
    have hC : IsIntegral ℤ (E i).c₄ := (hb.pow 2).sub (n24.mul ((two.mul (h4 i)).add ((h1 i).mul (h3 i))))
    have h := norm_b₂_div_twelve p (σ (E i).c₄)
      (Q484.Quant.integral_norm_le_one (IsIntegral.map σ.toIntAlgHom hC))
    rw [map_div₀,map_ofNat,div_eq_mul_inv _ (2:K),norm_mul]
    exact (mul_le_mul h (disk_inv_two (K:=K) p) (norm_nonneg _) (by positivity)).trans
      (by rw [← pow_succ]; exact le_self_pow₀ (one_le_pow₀ hp1) (by decide))
  · intro j
    have hr (t) : root t ≠ 0 := by
      intro hz
      have hh := hroot t
      rw [hz,zero_pow (NeZero.ne N)] at hh
      exact zero_ne_one hh
    simp [x,chosenManyGeneratorPoint,hr]

#print axioms psiManyRawInitial
end Q484.Signed.Direct
