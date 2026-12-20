import Q484.MixedFull.TrueTorusCost
import Q484.MixedFull.TrueTorusReg

namespace Q484.Mixed
open Q484.Local Q484.AddChange NumberField

variable {F T S : Type} [Field F] [NumberField F] [Fintype T] {d : ℕ}

theorem trueTorusJoint (J : ℕ) (y : T → Fˣ) (χ : S → T → ℤ)
    (weights : S → Fin d → ℤ) {A B H : ℝ} (hA : 0 ≤ A)
    (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ A)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ B)
    (hy : jointEnvelope (K := F) (fun z => ∃ i, (y i : F) = z ∨ (y i : F)⁻¹ = z) H) :
    jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧
      torusJet y (χ u) (fun i => (weights u i : F)) j = z)
      (A * H + Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := hy
  refine ⟨fun v => A * f v + Real.log ((v (J.factorial : F))⁻¹),
    fun v => A * a v + J * Real.log (max 1 B),
    fun v => add_nonneg (mul_nonneg hA (hf v)) (integerLog_nonneg _ v),
    fun v => add_nonneg (mul_nonneg hA (ha v)) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (le_max_left _ _))), ?_, ?_, ?_⟩
  · rintro v _ ⟨u,k,hk,rfl⟩
    have hv : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [Real.exp_add, Real.exp_log (inv_pos.mpr hv)]
    exact trueTorusFinite v y (χ u) (weights u) (hχ u) (hf v)
      (fun i => cf v _ ⟨i,Or.inl rfl⟩) (fun i => cf v _ ⟨i,Or.inr rfl⟩) k hk
  · rintro v _ ⟨u,k,hk,rfl⟩
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact trueTorusArch v.embedding y (χ u) (weights u) (hχ u) (ha v)
      (fun i => ca v _ ⟨i,Or.inl rfl⟩) (fun i => ca v _ ⟨i,Or.inr rfl⟩) (hw u) k hk
  · intro s
    exact (trueTorusCost s f a J A B).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (cc s) hA) le_rfl) le_rfl)

#print axioms trueTorusJoint
end Q484.Mixed
