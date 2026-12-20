import Q484.MixedFull.TrueTorusJoint
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.AddChange NumberField
open scoped Classical
variable {F T Y Ω : Type} [Field F] [NumberField F] [Fintype T] {d N J : ℕ}

private theorem unitAbs {x : ℝ} (hx : 0 ≤ x) (hn : 0 < N) (he : x^N = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h|h|h
  · exact False.elim ((pow_lt_one₀ hx h hn.ne').ne he)
  · exact h
  · exact False.elim ((one_lt_pow₀ h hn.ne').ne he.symm)

theorem rootJetFinite (v : FinitePlace F) (y : T → Fˣ) (a : T → ℤ) (w : Fin d → ℤ)
    (hn : 0 < N) (hy : ∀ i, (y i : F)^N = 1) (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    v (torusJet y a (fun i => (w i : F)) k) ≤ (v (J.factorial : F))⁻¹ := by
  have h (i : T) : v (y i : F) = 1 :=
    unitAbs (v.val.nonneg _) hn (by rw [← map_pow, hy, map_one])
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    trueTorusFinite v y a w le_rfl (le_refl (0:ℝ))
      (fun i => by rw [h, Real.exp_zero]) (fun i => by rw [map_inv₀,h,inv_one,Real.exp_zero]) k hk

theorem rootJetArch (σ : F →+* ℂ) (y : T → Fˣ) (a : T → ℤ) (w : Fin d → ℤ)
    (hn : 0 < N) (hy : ∀ i, (y i : F)^N = 1) {B : ℝ} (hw : ∀ i, |(w i : ℝ)| ≤ B)
    (k : Fin d → ℕ) (hk : (∑ i, k i) ≤ J) :
    ‖σ (torusJet y a (fun i => (w i : F)) k)‖ ≤ (max 1 B)^J := by
  have h (i : T) : ‖σ (y i : F)‖ = 1 :=
    unitAbs (norm_nonneg _) hn (by rw [← norm_pow, ← map_pow, hy, map_one,norm_one])
  simpa only [mul_zero, Real.exp_zero, one_mul] using
    trueTorusArch σ y a w le_rfl (le_refl (0:ℝ))
      (fun i => by rw [h,Real.exp_zero]) (fun i => by rw [map_inv₀,norm_inv,h,inv_one,Real.exp_zero]) hw k hk

theorem rootJetJoint (J : ℕ) (y : Y → T → Fˣ) (a : Ω → T → ℤ) (w : Ω → Fin d → ℤ)
    (hn : 0 < N) (hy : ∀ x i, (y x i : F)^N = 1) {B : ℝ} (hw : ∀ u i, |(w u i : ℝ)| ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ u x k, (∑ i, k i) ≤ J ∧
      torusJet (y x) (a u) (fun i => (w u i : F)) k = z)
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) := by
  refine ⟨fun v => Real.log ((v (J.factorial : F))⁻¹), fun _ => J * Real.log (max 1 B),
    integerLog_nonneg _, fun _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _)),
    ?_, ?_, ?_⟩
  · rintro v _ ⟨u,x,k,hk,rfl⟩
    have hv : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))
    rw [Real.exp_log (inv_pos.mpr hv)]
    exact rootJetFinite v _ _ (w u) hn (hy x) k hk
  · rintro v _ ⟨u,x,k,hk,rfl⟩
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact rootJetArch v.embedding _ _ (w u) hn (hy x) (hw u) k hk
  · intro s
    simpa only [zero_mul,zero_add] using trueTorusCost s (fun _ => 0) (fun _ => 0) J 0 B

#print axioms rootJetJoint
end Q484.QuantTheta

