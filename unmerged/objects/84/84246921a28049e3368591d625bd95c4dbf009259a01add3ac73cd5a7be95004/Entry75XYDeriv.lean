import Q484.JointCrystal.Entry75ExpCofinite
import Q484.Crystal.TracePeriodPair
namespace Q484.JointCrystal
open Filter Topology Q484.Crystal
open scoped PeriodPair

theorem entry75XYDeriv {C k : Type*} [AddCommGroup C]
    (L : PeriodPair) (exp : ℂ →+ C) (ker : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (ev : k → C → ℂ) (X Y : k) (b a₁ a₃ : ℂ)
    (hx : ∀ v ∉ L.lattice, ev X (exp v) = ℘[L] v - b)
    (hy : ∀ v ∉ L.lattice, 2 * ev Y (exp v) + a₁ * ev X (exp v) + a₃ = ℘'[L] v)
    (z : ℂ) :
    (∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev X (exp v)) w) ∧
    (∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v => ev Y (exp v)) w) := by
  have ne : ∀ᶠ P : C in cofinite, P ≠ 0 := eventually_cofinite.mpr (by simp)
  apply eventually_and.mp
  filter_upwards [(entry75ExpCofinite L exp ker z).eventually ne] with w hn
  have hw : w ∉ L.lattice := fun h => hn ((ker w).mpr h)
  have good : ∀ᶠ v in 𝓝 w, v ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hw
  have eqx : (fun v => ev X (exp v)) =ᶠ[𝓝 w] fun v => ℘[L] v - b :=
    good.mono fun v hv => hx v hv
  have dx : DifferentiableAt ℂ (fun v => ev X (exp v)) w :=
    ((trace_period_dx L w hw).sub_const b).differentiableAt.congr_of_eventuallyEq eqx
  refine ⟨dx,?_⟩
  have eqy : (fun v => ev Y (exp v)) =ᶠ[𝓝 w]
      fun v => (℘'[L] v - a₁ * ev X (exp v) - a₃) / 2 := by
    filter_upwards [good] with v hv
    rw [← hy v hv]
    ring
  exact ((((trace_period_dy L w hw).differentiableAt.sub (dx.const_mul a₁)).sub
    (differentiableAt_const a₃)).div_const 2).congr_of_eventuallyEq eqy

#print axioms entry75XYDeriv
end Q484.JointCrystal
