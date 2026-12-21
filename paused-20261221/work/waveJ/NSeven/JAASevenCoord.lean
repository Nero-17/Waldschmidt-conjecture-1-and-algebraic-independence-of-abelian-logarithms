import JZNSevenCoord
open Filter Topology
namespace Q484.AddGauss

theorem jaaNSeven_left_inverse_strict {L V : Type*} [NontriviallyNormedField L]
    [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V]
    {g e : V → V} (hg0 : g 0 = 0)
    (hd : HasStrictFDerivAt g (ContinuousLinearMap.id L V) 0)
    (he : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x) :
    HasStrictFDerivAt e (ContinuousLinearMap.id L V) 0 := by
  have hi : HasStrictFDerivAt g (ContinuousLinearEquiv.refl L V : V →L[L] V) 0 := hd
  have h := hi.to_local_left_inverse (g := e) he
  rw [hg0] at h
  exact h

end Q484.AddGauss
