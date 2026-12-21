import Q484.Spectral.GaussianLaurent
import Q484.Spectral.LaurentNodes
namespace Q484.Spectral
theorem actualNodeShift29 (f : GaussianInt →+* ℂ) (d m L : ℕ)
    (i : Fin (2*L+1)) (p : Polynomial GaussianInt) :
    gaussianEval f (d+m) (laurentNodes L i) p * (laurentNodes L i)^m =
      gaussianEval f d (laurentNodes L i) p := by
  have hz := laurentNodes_ne_zero L i
  unfold gaussianEval
  rw [mul_right_comm, ← zpow_natCast (laurentNodes L i) m, ← zpow_add₀ hz]
  have he : -((↑(d+m) : ℤ)) + (m : ℤ) = -(d : ℤ) := by omega
  rw [he]
#print axioms actualNodeShift29
end Q484.Spectral
