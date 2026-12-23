import N15SaturatedKernelLattice
import N15PositiveLift
import N15LiftBasis
import N15SharedOrthogonal
import JMapHeightN15Kernel

namespace Q484.OneEquation

/-- Lines 1490–1497 for a single real equation on the ambient space W. -/
theorem n15ActualKernelCovolume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (Φ : E →L[ℝ] ℝ) (integral : ∀ x ∈ L, ∃ n : ℤ, Φ x = (n : ℝ))
    (nonzero : ∃ x ∈ L, Φ x ≠ 0) :
    let K := L.comap ((LinearMap.ker Φ.toLinearMap).subtype.restrictScalars ℤ)
    ∃ (_hd : DiscreteTopology K) (_hl : IsZLattice ℝ K),
      Module.finrank ℝ (LinearMap.ker Φ.toLinearMap) + 1 = Module.finrank ℝ E ∧
      ZLattice.covolume K ≤ ‖Φ‖ * ZLattice.covolume L := by
  intro K
  obtain ⟨sat, hd, hl, w, hw, hk⟩ := n15SaturatedKernelLattice L Φ integral nonzero
  letI : DiscreteTopology K := hd
  letI : IsZLattice ℝ K := hl
  obtain ⟨g, hg, z, hz, lift, decomp⟩ := Q484.Mixed.n15PositiveLift L Φ integral nonzero
  obtain ⟨v, initial, last, hv, hs⟩ :=
    n15_lift_basis L Φ K sat w hw hk g hg z hz lift decomp
  obtain ⟨u, t, ho, ht, hop, htp, common⟩ :=
    n15_shared_orthogonal Φ v w hv hw initial
  have bound := n15_kernel L Φ K sat v u w t hv hs ho ht hw hk hop htp initial common
    g hg ((congrArg Φ last).trans lift)
  exact ⟨hd, hl, bound.1, bound.2.2⟩

#print axioms n15ActualKernelCovolume
end Q484.OneEquation
