import Q484.JointCrystal.Entry75GermFaithful
import Q484.Crystal.TraceGenericFraction
import Q484.Crystal.TraceLaurentOrigin
namespace Q484.JointCrystal
open Q484.Crystal Filter Topology
set_option maxHeartbeats 1800000

private theorem smoothGermCongr {z : ℂ} {f g : ℂ → ℂ}
    (he : ∀ᶠ w in 𝓝[≠] z, f w = g w)
    (hd : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ g w) :
    ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ f w := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr he,self_mem_nhdsWithin,hd]
    with w h hw d
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hw)] at h
  exact d.congr_of_eventuallyEq h

variable {F : Type*} [Field F] [Algebra F ℂ] (E : WeierstrassCurve F)
local notation "κ" => E.toAffine.FunctionField

theorem entry75GermSmooth (z : ℂ) (val : κ → ℂ → ℂ)
    (add : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x+y) w = val x w + val y w)
    (mul : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x*y) w = val x w * val y w)
    (const : ∀ c : F, ∀ᶠ w in 𝓝[≠] z, val (algebraMap F κ c) w = algebraMap F ℂ c)
    (hx : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (val (traceGenericX E.toAffine)) w)
    (hy : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (val (traceGenericY E.toAffine)) w)
    (x : κ) : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (val x) w := by
  let R := Algebra.adjoin F ({traceGenericX E.toAffine,traceGenericY E.toAffine} : Set κ)
  letI : IsFractionRing R κ := trace_generic_fraction E.toAffine
  have gen (a : κ) (h : a ∈ R) : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (val a) w := by
    unfold R at h
    induction h using Algebra.adjoin_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact hx
      · exact hy
    | algebraMap a =>
      exact smoothGermCongr (g := fun _ => algebraMap F ℂ a) (const a)
        (Eventually.of_forall fun _ => differentiableAt_const _)
    | add a b _ _ ha hb =>
      apply smoothGermCongr (g := fun w => val a w + val b w) (add a b)
      filter_upwards [ha,hb] with w da db using da.add db
    | mul a b _ _ ha hb =>
      apply smoothGermCongr (g := fun w => val a w * val b w) (mul a b)
      filter_upwards [ha,hb] with w da db using da.mul db
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
  have hn : (b : κ) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  change (a : κ) / (b : κ) = x at he
  have hne := entry75GermNonzero z val mul const b hn
  apply smoothGermCongr (g := fun w => val a w / val b w)
  · filter_upwards [mul x b,hne] with w hm hw
    rw [← he,div_mul_cancel₀ _ hn,he] at hm
    exact (eq_div_iff hw).mpr hm.symm
  · filter_upwards [gen a a.property,gen b b.property,hne] with w ha hb' hw using ha.div hb' hw
#print axioms entry75GermSmooth
end Q484.JointCrystal
