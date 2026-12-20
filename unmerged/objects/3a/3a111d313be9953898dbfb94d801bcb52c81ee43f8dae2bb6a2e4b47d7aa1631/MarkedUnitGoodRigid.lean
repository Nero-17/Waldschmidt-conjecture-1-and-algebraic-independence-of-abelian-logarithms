import Q484.HeightFull.RigidAnalyticFrame
namespace Q484.Height.MarkedUnit
open Filter Topology
theorem goodRigid {Λ : ℤ × ℤ →+ ℂ}
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (good : Set ℂ) (dense : Dense good) (shift : ∀ z ∈ good, ∀ a, z+Λ a ∈ good)
    (Y : ℂ → ℂ) (per : ∀ z ∈ good, ∀ a, Y (z+Λ a) = Y z)
    (loc : ∀ z, ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ (z = 0 → U z = 1) ∧
      ∀ᶠ w in 𝓝 z, w ∈ good → Y w = U w) :
    ∀ z ∈ good, Y z = 1 := by
  choose u ha ax he using loc
  let U := fun z => u z z
  have diff : Differentiable ℂ U := by
    intro z
    apply (ha z).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(ha z).eventually_analyticAt,(he z).eventually_nhds] with w hw ew
    change u w w = u z w
    by_contra h
    have ne := ((ha w).continuousAt.sub hw.continuousAt).eventually_ne (sub_ne_zero.mpr h)
    apply mem_closure_iff_frequently.mp (dense w)
    filter_upwards [he w,ew,ne] with t h1 h2 ht hg
    exact ht (sub_eq_zero.mpr ((h1 hg).symm.trans (h2 hg)))
  have on : ∀ z ∈ good, Y z = U z := fun z => (he z).self_of_nhds
  have periodic (z : ℂ) (a : ℤ × ℤ) : U (z + Λ a) = U z := by
    have closed : IsClosed {w | U (w + Λ a) = U w} :=
      isClosed_eq (diff.continuous.comp (continuous_id.add continuous_const)) diff.continuous
    apply (closure_minimal _ closed) (dense z)
    intro w hw
    exact ((on _ (shift w hw a)).symm.trans (per w hw a)).trans (on _ hw)
  intro z hz
  exact (on z hz).trans (rigid_multiplier_one fund (fun a _ => U a) (fun _ => diff)
    (fun x _ a => periodic x a) (fun _ => ax 0 rfl) z 0)
#print axioms goodRigid
end Q484.Height.MarkedUnit
