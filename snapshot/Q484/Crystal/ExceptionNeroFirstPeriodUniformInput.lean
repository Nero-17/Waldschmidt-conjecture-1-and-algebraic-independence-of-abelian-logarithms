import Q484.Crystal.ExceptionNeroFirstPeriodLocal
import Q484.Crystal.ExceptionNeroFirstPeriodDerivative

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology

theorem firstPeriodUniformLocal {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ex : ℂ →+ G) (ey : ℂ →+ H) (vc : G →+ H)
    (a : ℂ) (localEq : ∀ᶠ z in 𝓝 (0 : ℂ), vc (ex z) = ey (a*z)) :
    ∀ z, vc (ex z) = ey (a*z) := by
  let π : ℂ × ℂ →+ ℂ := { toFun := Prod.fst, map_zero' := rfl, map_add' := by intros; rfl }
  have h := firstPeriodLocal (ex.comp π) (ey.comp π) vc !![a,0;0,0]
    (by
      have ht : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 0) (𝓝 0) :=
        continuous_fst.continuousAt
      filter_upwards [ht.eventually localEq] with p hp
      change ey (a*p.1+0*p.2) = vc (ex p.1)
      simpa using hp.symm)
  intro z
  have eq := h z 0
  change ey (a*z+0*0) = vc (ex z) at eq
  simpa using eq.symm

theorem firstPeriodUniformInput {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ex : ℂ →+ G) (ey : ℂ →+ H) (vc : G →+ H)
    (a : ℂ) (g : ℂ → ℂ) (dg : HasDerivAt g a 0)
    (double : ∀ᶠ z in 𝓝 (0 : ℂ), g (z+z) = g z + g z)
    (lift : ∀ᶠ z in 𝓝 (0 : ℂ), vc (ex z) = ey (g z)) :
    ∀ z, vc (ex z) = ey (a*z) := by
  apply firstPeriodUniformLocal ex ey vc a
  filter_upwards [lift, firstPeriodDerivative g _ dg.hasFDerivAt double] with z hz he
  rw [hz,he]
  simp [mul_comm]

#print axioms firstPeriodUniformInput
end Q484.Crystal.NeroFirstCopy
