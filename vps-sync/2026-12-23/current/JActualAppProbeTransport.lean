import JActualAppNodeStep
import JActualAppChainExpense
import Q484.Tensor.ProbeNormalSupport
namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
theorem probePlacedTransport29 {S I : Type} [Fintype S] [Fintype I]
    {f : ProbeImage} {x : S → ℝ × ℝ} {Q : OrdinarySystem S} {a : ℝ}
    (hn : ProbeNormal f.cost x Q a) (ha : 0 < a)
    (p : I → S) (D : I → Type) [∀ i, Fintype (D i)]
    (V : (∀ i, D i) → ℂ) (c : ℝ)
    (h : f.cost I (fun i => x (p i)) D V ≤ c) :
    Q.placed p D V ≤ exp (c * log 2 / a) := by
  by_cases hv : V = 0
  · subst V
    rw [probePlacedZero Q p D]
    exact (exp_pos _).le
  rcases (Q.placedNonneg p D V).eq_or_lt with hz | hp
  · rw [← hz]
    exact (exp_pos _).le
  rw [hn.placed p D V hv, ← mul_div_assoc, div_le_iff₀
    (log_pos (by norm_num : (1:ℝ)<2))] at h
  rw [← log_le_log_iff hp (exp_pos _), log_exp, le_div_iff₀ ha, mul_comm _ a]
  exact h

theorem probeStepTransport29 {s : ℕ} {C H : Type} [Fintype C] [Fintype H]
    {f : ProbeImage} {x : ExtendedSites s → ℝ × ℝ}
    {Q : OrdinarySystem (ExtendedSites s)} {a : ℝ}
    (hn : ProbeNormal f.cost x Q a) (ha : 0 < a) (j : Fin s)
    (V : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ) (c : ℝ)
    (h : f.cost (Bool × Bool) (fun i => x (stepSite j i))
      (correctionTarget C H) (actualStep V A B) ≤ c) :
    Q.placed (stepSite j) (correctionTarget C H) (actualStep V A B) ≤ exp (c * log 2 / a) :=
  probePlacedTransport29 (f := f) hn ha (stepSite j) (correctionTarget C H)
    (actualStep V A B) c h
#print axioms probeStepTransport29
end Q484.Spectral
