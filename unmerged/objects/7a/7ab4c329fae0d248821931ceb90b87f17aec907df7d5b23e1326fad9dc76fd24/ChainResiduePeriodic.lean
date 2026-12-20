import Mathlib
namespace Q484.JointCrystal
open MeasureTheory Set
set_option maxHeartbeats 900000

theorem chainResidueSegment (G : ℂ → ℂ) (c b : ℂ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (c + t • b))
    (endpoints : G (c + b) = G c) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ G (c + t • b) b) = 0 := by
  have cont : ContinuousOn (fun t : ℝ => fderiv ℝ G (c + t • b) b) (Icc 0 1) := by
    intro t ht
    have hc : ContinuousAt (fun t : ℝ => c + t • b) t := by fun_prop
    exact (((h t ht).continuousAt_fderiv one_ne_zero |>.comp (f := fun s : ℝ => c + s • b) hc).clm_apply
      continuousAt_const).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => G (c + s • b)) (fderiv ℝ G (c + t • b) b) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp : HasDerivAt (fun s : ℝ => c + s • b) b t := by
      simpa using ((hasDerivAt_id' t).smul_const b).const_add c
    exact (h t ht).differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => c + s • b) t hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (cont.intervalIntegrable_of_Icc zero_le_one)]
  simp [endpoints]

theorem chainResiduePeriodic (G : ℂ → ℂ) (a b c : ℂ)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 G (c + x • a + y • b))
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, G (c + x • a + b) = G (c + x • a))
    (ha : ∀ y ∈ Icc (0 : ℝ) 1, G (c + a + y • b) = G (c + y • b)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ G (c + x • a + y • b) b) = 0 ∧
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ G (c + x • a + y • b) a) = 0 := by
  constructor
  · refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => chainResidueSegment G _ _ (h x hx) (hb x hx)
  · let F := fun x y : ℝ => fderiv ℝ G (c + x • a + y • b) a
    have hc : ContinuousOn F.uncurry (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
      intro p hp
      have hf : ContinuousAt (fun q : ℝ × ℝ => c + q.1 • a + q.2 • b) p := by fun_prop
      exact (((h p.1 hp.1 p.2 hp.2).continuousAt_fderiv one_ne_zero |>.comp (f := fun q : ℝ × ℝ => c + q.1 • a + q.2 • b) hf).clm_apply
        continuousAt_const).continuousWithinAt
    have hi : IntegrableOn F.uncurry (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) := by
      rw [uIoc_of_le zero_le_one]
      exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    refine (intervalIntegral_intervalIntegral_swap hi).trans ?_
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) ?_).trans (by simp)
    rw [uIcc_of_le zero_le_one]
    intro y hy
    simp only [F, add_right_comm c _ (y • b)]
    apply chainResidueSegment
    · intro x hx
      rw [add_right_comm]
      exact h x hx y hy
    · rw [add_right_comm]
      exact ha y hy

#print axioms chainResiduePeriodic
end Q484.JointCrystal

