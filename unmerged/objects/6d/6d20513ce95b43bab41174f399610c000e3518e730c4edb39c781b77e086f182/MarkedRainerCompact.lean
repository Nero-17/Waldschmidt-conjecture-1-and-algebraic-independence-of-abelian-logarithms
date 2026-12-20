import Q484.HeightComplex.MarkedRainer
import Q484.HeightComplex.PoleGap
namespace Q484.Height.FW
open Filter Topology
noncomputable section

def RainerCompact (P : Periods) : Prop :=
  ∀ (U : Finset ℂ) (H : ℂ → ℂ),
    (∀ x ∈ U, ∀ y ∈ U, ∀ k, x-y = period P k → x=y) →
    (∀ x, offMarks P U x → AnalyticAt ℂ H x) →
    (∀ k x, offMarks P U x → H (x + period P k) = H x) →
    (∑ x ∈ U, res H x) = 0

theorem rainerTotal_of_compact {P : Periods} (h : RainerCompact P) : RainerTotal P := by
  intro U H pair reg per
  refine ⟨?_,h U H pair reg per⟩
  obtain ⟨δ,pos,sep⟩ := hpPoleGap P (fun _ : Unit => U) (fun _ => pair)
  intro x hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x pos)] with t ht hb
  apply reg
  intro y hy k e
  have ne : x ≠ y ∨ k ≠ 0 := by
    by_contra! he
    rw [← he.1,he.2] at e
    exact ht (sub_eq_zero.mp (by simpa [period] using e))
  have se := sep () x hx y hy k ne
  rw [← e, show x-y-(t-y) = -(t-x) by ring, norm_neg] at se
  exact (not_lt.mpr se) (by simpa only [Metric.mem_ball,dist_eq_norm] using hb)

#print axioms rainerTotal_of_compact
end
end Q484.Height.FW
