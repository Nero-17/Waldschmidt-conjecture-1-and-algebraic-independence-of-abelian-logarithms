import Q484.HeightFull.VectorSigmaDifference
import Q484.HeightFull.DivisionDistributionZero
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Filter Topology Q484.Crystal
set_option maxHeartbeats 1000000
variable {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (L : PeriodPair)
include h

private theorem sigmaReg (norm : deriv (deriv S) 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableAt ℂ g 0 ∧ g 0 = 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), deriv S z / S z = g z + z⁻¹ := by
  let U := dslope S 0
  have an (z : ℂ) : AnalyticAt ℂ U z := (h.diff.analyticAt z).dslope 0
  have hu : U 0 = 1 := by simp [U,dslope,h.one]
  have fac (z : ℂ) : S z = z * U z := by
    by_cases hz : z = 0
    · simp [hz,h.zero]
    simp [U,dslope,hz,slope_def_module,h.zero,smul_eq_mul]
  have eq (z : ℂ) : deriv S z = 1 * U z + z * deriv U z :=
    (h.diff z).hasDerivAt.unique (((hasDerivAt_id' z).mul
      (an z).differentiableAt.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fac))
  have e := (h.diff.analyticAt 0).deriv.differentiableAt.hasDerivAt.unique
    ((((an 0).differentiableAt.hasDerivAt.const_mul 1).add ((hasDerivAt_id' (0:ℂ)).mul
      (an 0).deriv.differentiableAt.hasDerivAt)).congr_of_eventuallyEq (Eventually.of_forall eq))
  have du : deriv U 0 = 0 := by
    rw [norm] at e
    linear_combination -e / 2
  have nz : U 0 ≠ 0 := hu.trans_ne one_ne_zero
  refine ⟨fun z => deriv U z / U z,(an 0).deriv.differentiableAt.div
    (an 0).differentiableAt nz,by simp [du],?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    ((an 0).continuousAt.eventually_ne nz)] with z hz hU
  change z ≠ 0 at hz
  change U z ≠ 0 at hU
  rw [eq z,fac z]
  field_simp
  <;> ring

theorem vectorSigmaOdd (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z ∈ L.lattice, ∃ a, periods a = z) :
    ∀ z, S (-z) = -S z := by
  let Z := fun z => deriv S z / S z
  have neg (z : ℂ) (hz : z ∉ L.lattice) : -z ∉ L.lattice := by simpa using hz
  have nz (z : ℂ) (hz : z ∉ L.lattice) := mt (zeros z).mp hz
  have dz (z : ℂ) (hz : z ∉ L.lattice) : DifferentiableAt ℂ Z z :=
    (h.diff.analyticAt z).deriv.differentiableAt.div (h.diff z) (nz z hz)
  let f := fun z => Z z + Z (-z)
  have hd (z : ℂ) (hz : z ∉ L.lattice) : DifferentiableAt ℂ f z :=
    (dz z hz).add ((dz _ (neg z hz)).comp z differentiableAt_id.neg)
  have hp (w : ℂ) (hw : w ∈ L.lattice) (z : ℂ) (hz : z ∉ L.lattice) : f (z+w) = f z := by
    obtain ⟨a,rfl⟩ := lat w hw
    unfold f Z
    rw [neg_add,← map_neg,h.zeta_translation a z (nz z hz),
      h.zeta_translation (-a) (-z) (nz _ (neg z hz)),map_neg]
    ring
  obtain ⟨g,hg,g0,he⟩ := sigmaReg h norm
  have ht : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hn : ContinuousAt (fun z : ℂ => -z) 0 := by fun_prop
      simpa only [neg_zero] using hn.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr hz
  have heq : f =ᶠ[𝓝[≠] 0] fun z => g z + g (-z) := by
    filter_upwards [he,ht.eventually he] with z ha hb
    unfold f Z
    rw [ha,hb,inv_neg]
    ring
  have hg' : DifferentiableAt ℂ g (-0) := by simpa using hg
  obtain ⟨F,hF,per,agree⟩ := vectorFill L f _ hd hp
    (hg.add (hg'.comp 0 differentiableAt_id.neg)) heq
  have f0 : F 0 = 0 := by
    have ha : F =ᶠ[𝓝[≠] 0] fun z => g z + g (-z) := by
      refine EventuallyEq.trans ?_ heq
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hl
      exact agree z (fun h => hl ⟨h,hz⟩)
    have hc : ContinuousAt (fun z => g z + g (-z)) 0 :=
      (hg.add (hg'.comp 0 differentiableAt_id.neg)).continuousAt
    simpa [g0] using tendsto_nhds_unique_of_eventuallyEq
      ((hF 0).continuousAt.continuousWithinAt) hc.continuousWithinAt ha
  have dr (z : ℂ) (hz : z ∉ L.lattice) :
      HasDerivAt (fun t => S (-t) / S t) 0 z := by
    have e := vectorPeriodic L F hF per z
    rw [agree z hz,f0] at e
    unfold f Z at e
    have a := nz z hz
    have b := nz _ (neg z hz)
    field_simp at e
    have dl := ((h.diff (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg).div
      (h.diff z).hasDerivAt a
    convert dl using 1
    · rfl
    change 0 = (deriv S (-z) * (-1) * S z - S (-z) * deriv S z) / S z ^ 2
    field_simp
    linear_combination e
  obtain ⟨c,hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (trace_period_connected L) (f := fun t => S (-t) / S t)
    (fun z hz => (dr z hz).differentiableAt.differentiableWithinAt)
    (fun {z} hz => (dr z hz).deriv)
  have eq (z : ℂ) : S (-z) = c * S z := by
    by_cases hz : z ∈ L.lattice
    · rw [(zeros _).mpr (L.lattice.neg_mem hz),(zeros _).mpr hz,mul_zero]
    exact (div_eq_iff (nz z hz)).mp (hc z hz)
  have ee := ((h.diff (-0)).hasDerivAt.comp (0:ℂ) (hasDerivAt_id' (0:ℂ)).neg).unique
    (((h.diff 0).hasDerivAt.const_mul c).congr_of_eventuallyEq (Eventually.of_forall eq))
  simp only [neg_zero,h.one,mul_one,one_mul] at ee
  intro z
  rw [eq,← ee,neg_one_mul]

#print axioms vectorSigmaOdd
end Q484.HeightFull
