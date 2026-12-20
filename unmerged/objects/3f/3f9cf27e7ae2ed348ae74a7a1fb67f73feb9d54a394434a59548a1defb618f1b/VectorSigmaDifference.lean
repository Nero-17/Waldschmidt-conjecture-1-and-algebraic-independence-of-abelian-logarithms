import Q484.HeightFull.VectorSigmaDisc
import Q484.HeightFull.VectorFill
import Q484.HeightFull.VectorPeriodic
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Filter Topology
open scoped PeriodPair
set_option maxHeartbeats 900000
variable {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (L : PeriodPair)

private theorem evenSecond (F : ℂ → ℂ) (hf : AnalyticAt ℂ F 0) (zero : F 0 = 0)
    (even : ∀ z, F (-z) = F z) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧ ∀ z ≠ 0, g z = F z / z^2 := by
  have hm : AnalyticAt ℂ F (-0) := by simpa using hf
  have lhs := hm.differentiableAt.hasDerivAt.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg
  have eq := lhs.unique (hf.differentiableAt.hasDerivAt.congr_of_eventuallyEq
    (Eventually.of_forall even))
  simp only [neg_zero,mul_neg,mul_one] at eq
  have du : deriv F 0 = 0 := by linear_combination -(1/2:ℂ)*eq
  refine ⟨dslope (dslope F 0) 0,((hf.dslope 0).dslope 0).differentiableAt,?_⟩
  intro z hz
  rw [dslope_of_ne _ hz,slope_def_field,dslope_same,du,dslope_of_ne _ hz,slope_def_field,zero]
  simp [div_div,pow_two]

include h
private theorem sigmaRemove (odd : ∀ z, S (-z) = -S z) (v : ℂ) (hv : S v ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧
    (fun z => S (z+v)*S (z-v)/(S z^2*S v^2) + ℘[L] z) =ᶠ[𝓝[≠] 0] g := by
  let U := dslope S 0
  have hu : U 0 = 1 := by simp [U,dslope,h.one]
  have factor (z : ℂ) : S z = z*U z := by
    by_cases hz : z = 0
    · simp [hz,h.zero]
    simp [U,dslope,hz,slope_def_module,h.zero,smul_eq_mul]
    <;> field_simp
  have even (z : ℂ) : U (-z) = U z := by
    by_cases hz : z = 0
    · simp [hz]
    apply mul_left_cancel₀ (neg_ne_zero.mpr hz)
    rw [← factor,odd,factor z,neg_mul]
  let F := fun z => S (z+v)*S (z-v)/(U z^2*S v^2) + 1
  have au : AnalyticAt ℂ U 0 := (h.diff.analyticAt 0).dslope 0
  have ap : AnalyticAt ℂ (fun z => S (z+v)) 0 :=
    ((h.diff.comp (differentiable_id.add (differentiable_const v))).analyticAt 0)
  have am : AnalyticAt ℂ (fun z => S (z-v)) 0 :=
    ((h.diff.comp (differentiable_id.sub (differentiable_const v))).analyticAt 0)
  have af : AnalyticAt ℂ F 0 :=
    ((ap.mul am).div ((au.pow 2).mul analyticAt_const) (by simp [hu,hv])).add analyticAt_const
  have f0 : F 0 = 0 := by simp [F,hu,odd,pow_two,hv]
  have ef (z : ℂ) : F (-z) = F z := by
    unfold F
    rw [show -z+v = -(z-v) by ring,show -z-v = -(z+v) by ring,odd,odd,even,neg_mul_neg,mul_comm]
  obtain ⟨g,hg,eg⟩ := evenSecond F af f0 ef
  have hd := (L.differentiableOn_weierstrassPExcept 0).differentiableAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  refine ⟨fun z => g z + L.weierstrassPExcept 0 z,hg.add hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (au.continuousAt.eventually_ne (by rw [hu]; exact one_ne_zero))] with z hz hU
  change z ≠ 0 at hz
  change U z ≠ 0 at hU
  have ep := L.weierstrassPExcept_add 0 z
  simp only [Submodule.coe_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,div_zero] at ep
  rw [eg z hz,← ep,factor z]
  unfold F
  field_simp
  ring

end Q484.HeightFull
