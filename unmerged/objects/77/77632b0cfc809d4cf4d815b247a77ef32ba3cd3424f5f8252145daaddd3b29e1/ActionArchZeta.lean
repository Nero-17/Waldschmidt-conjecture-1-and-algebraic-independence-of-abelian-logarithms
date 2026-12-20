import Q484.HeightFull.VectorArchInput
namespace Q484.HeightFull
open Filter Topology

theorem actionArchShift (S : ℂ → ℂ) (ω η : ℂ)
    (h : ∀ z, S (z + 2*ω) = -Complex.exp (2*η*(z+ω)) * S z) :
    ∀ z, S (z + 2*ω) = -Complex.exp (2*η*(z+2*ω/2)) * S z := by
  intro z
  rw [show 2*ω/2 = ω by ring]
  exact h z

theorem actionArchZeta (S ζ P : ℂ → ℂ) (diff : Differentiable ℂ S)
    (eq : ∀ w, S w ≠ 0 → ζ w = deriv S w / S w)
    (z : ℂ) (hz : S z ≠ 0) (hd : HasDerivAt ζ (-P z) z) :
    HasDerivAt (fun w => deriv S w / S w) (-P z) z := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [(diff z).continuousAt.eventually_ne hz] with w hw
  exact (eq w hw).symm

#print axioms actionArchShift
#print axioms actionArchZeta
end Q484.HeightFull
