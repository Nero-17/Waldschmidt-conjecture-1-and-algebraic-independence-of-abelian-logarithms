import Q484.MixedSlots.Stopping

namespace Q484.MixedSlots
open Q484.General Q484.Scales Q484.Stopping

variable {ι : Type} [Fintype ι]

theorem slotRowEstimate {F : Set (ι → ℤ)} {h : ι → ℂ} {n : ℕ} {B : ℝ}
    (A : (ι → ℂ) →L[ℂ] (ι → ℂ))
    (stable : ∀ v ∈ equationSpace ℂ F, A v ∈ equationSpace ℂ F)
    (close : Metric.infDist h (equationSpace ℂ F : Set _) ≤ ((2:ℝ)^(n^5))⁻¹)
    (hB : 1 ≤ B) (rows : ∀ f ∈ F, ∀ i, ‖(f i : ℂ)‖ ≤ B) :
    ∀ f ∈ F, ‖∑ i, (f i : ℂ) * A h i‖ ≤
      ((2:ℝ)^(n^5))⁻¹ * ((Fintype.card ι : ℝ) * ‖A‖) * B := by
  have closed := (equationSpace ℂ F).closed_of_finiteDimensional
  obtain ⟨v,hv,he⟩ := closed.exists_infDist_eq_dist
    (show (equationSpace ℂ F : Set _).Nonempty from ⟨0, Submodule.zero_mem _⟩) h
  rw [he,dist_eq_norm] at close
  intro f hf
  have bound (i : ι) : |(f i : ℝ)| ≤ B := by
    simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using rows f hf i
  have est := integralForm_distance f bound (A h) (A v)
  rw [(equationSpace_iff _ _ _).mp (stable v hv) f hf,sub_zero,← map_sub] at est
  refine est.trans ?_
  calc
    _ ≤ (Fintype.card ι : ℝ) * B * (‖A‖ * ((2:ℝ)^(n^5))⁻¹) :=
      mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left close (norm_nonneg _))) (by positivity)
    _ = _ := by ring

theorem slotRowBounds [DecidableEq ι] {e : ι} {h : ι → ℂ} {G : Set (ι → ℤ)}
    {k p b d r j q : ℕ} {pool : Finset ℕ}
    (sel : DenseSelectedAt e h G k p b d r j q pool) :
    ∀ f ∈ stageSystem h G d (level b d) (cutoff b) r j, ∀ i,
      ‖(f i : ℂ)‖ ≤ (2:ℝ)^prevBits b r j := by
  intro f hf i
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
    ← Int.cast_abs, ← Int.natCast_natAbs]
  exact_mod_cast sel.rows f hf i

#print axioms slotRowEstimate
#print axioms slotRowBounds
end Q484.MixedSlots
