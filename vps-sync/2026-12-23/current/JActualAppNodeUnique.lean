import JActualAppChainExpense
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
theorem actualNodeUnique29 {S : Type} [Fintype S] [Nonempty S]
    (f : ProbeImage) (x : S → ℝ × ℝ) (Q E : OrdinarySystem S) (a b : ℝ)
    (hn : ProbeNormal f.cost x Q a) (he : ProbeNormal f.cost x E b) :
    a = b ∧ (0 < a → ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      Q.value D V = E.value D V) := by
  have hab : a = b := (hn.selector rfl).trans (he.selector rfl).symm
  refine ⟨hab, ?_⟩
  intro ha D _ V
  by_cases hv : V = 0
  · subst V
    rw [Q.zero, E.zero]
  have hQ := ordinary_one_le V hv (Q.value D) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit
  have hE := ordinary_one_le V hv (E.value D) (E.value (fun _ => Unit)) (E.mono _ _) E.unit
  have hcost := (hn.value D V hv).symm.trans (he.value D V hv)
  rw [← hab] at hcost
  have hquot := mul_left_cancel₀ ha.ne' hcost
  have hlog : log (Q.value D V) = log (E.value D V) := by
    have h := congrArg (fun z : ℝ => z * log 2) hquot
    simpa only [logb, div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'] using h
  have h := congrArg exp hlog
  rwa [exp_log (zero_lt_one.trans_le hQ), exp_log (zero_lt_one.trans_le hE)] at h
#print axioms actualNodeUnique29
end Q484.Spectral
