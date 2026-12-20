import Q484.SingleCrystal.ChainSigmaRegular
namespace Q484.JointCrystal
open Q484.Crystal Filter Metric
open scoped PeriodPair Topology Classical
set_option maxHeartbeats 1500000

theorem chainSigmaDisk (p : PeriodPair) (r : ℝ) (_hr : 0 < r) :
    ∃ s : Finset p.lattice, (∀ w : p.lattice, ‖w.val‖ < r ↔ w ∈ s) ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 r) ∧ H 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) r, z ∉ p.lattice →
          deriv H z = tracePeriodZeta p z - ∑ w ∈ s, (z-w.val)⁻¹ := by
  have disc : IsDiscrete (p.lattice : Set ℂ) := SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance
  have hf := ((isCompact_closedBall (0 : ℂ) r).inter_right p.isClosed_lattice).finite
    (disc.mono Set.inter_subset_right)
  have fin : {w : p.lattice | ‖w.val‖ < r}.Finite := by
    apply (hf.preimage (f := fun w : p.lattice => w.val) Subtype.val_injective.injOn).subset
    intro w hw
    exact ⟨by simpa using (show ‖w.val‖ < r from hw).le,w.property⟩
  let s := fin.toFinset
  have hs (w : p.lattice) : ‖w.val‖ < r ↔ w ∈ s := by simp [s]
  let g := fun z : ℂ => ∑' w : p.lattice, if w ∈ s then 0 else -traceNegativeZetaTerm w.val z
  let f := fun z : ℂ => g z + ∑ w ∈ s, (w.val⁻¹ + z/w.val^2)
  have df : DifferentiableOn ℂ f (ball 0 r) := by
    apply (chainSigmaRegular p r s (fun w => (hs w).mp)).add
    exact .fun_sum fun w _ => (differentiableOn_const _).add (differentiableOn_id.div_const _)
  obtain ⟨H,hH⟩ := df.isExactOn_ball
  refine ⟨s,hs,fun z => H z - H 0,fun z hz =>
    ((hH z hz).sub_const (H 0)).differentiableAt.differentiableWithinAt,sub_self _,?_⟩
  intro z hz _
  rw [((hH z hz).sub_const (H 0)).deriv]
  let t := fun w : p.lattice => if w ∈ s then -traceNegativeZetaTerm w.val z else 0
  have ht : HasSum t (∑ w ∈ s, t w) :=
    hasSum_sum_of_ne_finset_zero (fun w hw => if_neg hw)
  have hall : HasSum (fun w : p.lattice => -traceNegativeZetaTerm w.val z) (tracePeriodZeta p z) :=
    (trace_negative_zeta_sum p).hasSum.neg
  have hg : g z = tracePeriodZeta p z - ∑ w ∈ s, t w := by
    refine (tsum_congr ?_).trans (hall.sub ht).tsum_eq
    intro w
    simp only [t]
    split_ifs <;> simp
  have he : (∑ w ∈ s, t w) =
      (∑ w ∈ s, (z-w.val)⁻¹) + ∑ w ∈ s, (w.val⁻¹ + z/w.val^2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [t,if_pos hw,traceNegativeZetaTerm]
    ring
  unfold f
  rw [hg,he]
  ring
#print axioms chainSigmaDisk
end Q484.JointCrystal
