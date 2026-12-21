import JActualMilnePortCost
import Q484.Spectral.LatticeMeshBits
namespace Q484.Spectral
open Real Q484.Tensor
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 900000

theorem milneFoldedBound {r R : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) {S : Type} [Fintype S]
    (snap : ↥(latticeLocations (P R)) → S) :
    milneFoldedBits P snap ≤ (∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) *
      ((R ^ (r+2) : ℕ) : ℝ) := by
  rw [Nat.cast_pow]
  exact latticeMeshBits (P R) snap

theorem milnePortActualBits (extension : atg33Placement25) (comparison : atg34Comparison25)
    {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hr : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (V : (∀ u : N6Port P R, n6PortDim P u) → ℂ)
    {M : ℝ} (hv : V ≠ 0) :
    let snap := latticeMeshMap (P R) x origin hr hδ
    let physical := fun u : N6Port P R => latticePhysical (P R) x origin
      (latticeFreeLocation (P R) u.1 u.2.1 u.2.2.2)
    (∀ U ∈ n6CatTargets, ∀ p : ℝ × ℝ → U.Y,
      (∀ a b, U.dist (p a) (p b) ≤ cartesianLength a b) →
      U.cost (N6Port P R) (p ∘ physical) (n6PortDim P) V ≤ M) →
    ∀ T ∈ n6CompleteTargets, ∀ q : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → T.Y,
      (∀ a b, T.dist (q a) (q b) ≤ cartesianLength a.val b.val) →
      T.cost (N6Port P R) (q ∘ n6PortSite P snap) (n6PortDim P) V ≤ M + 2 * δ * ((∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) * ((R ^ (r+2) : ℕ) : ℝ)) := by
  intro snap physical moving
  exact milnePortCost extension comparison P x origin hr hδ V hv
    (milneFoldedBound P snap) moving

end Q484.Spectral
