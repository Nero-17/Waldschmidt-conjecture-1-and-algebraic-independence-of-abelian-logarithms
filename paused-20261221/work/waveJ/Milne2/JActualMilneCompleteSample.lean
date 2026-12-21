import JActualMilneCompletePullback
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.OneEquation Real Filter Topology
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneCompleteSample (extension : atg33Placement25) (comparison : atg34Comparison25)
    {r R : ℕ} {J : Type} [Fintype J] {P : ∀ R, J → FixedPorts r R}
    {x : Fin r → ℝ × ℝ} {i : J → Bool × ℝ → Fin r}
    (H : MeshChamberData P x direction i) {S : Type} [Fintype S] (y : S → ℝ × ℝ)
    (snap : ↥(latticeLocations (P R)) → S) {h : ℕ} {rate cost : ℝ}
    (hc : 0 ≤ cost) (hrate : 2 ≤ rate * ((R^(r+2):ℕ):ℝ))
    (hs : MeshImageSample (targetImages completeOrdinaryTargetsN6) y (P R) snap (R^(r+2)) h rate cost) :
    terminalSample n6CompleteTargets H y R snap (R^(r+2)) h rate cost
      (∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) := by
  obtain ⟨Y,V,hY,hsign,hbij,happrox,hcost⟩ := hs
  refine ⟨hc,?_,Y,V,hY,approximation_nonzero hY hsign happrox hrate,hsign,
    fun d hd => hbij (H.choice R d hd),happrox,?_⟩
  · rw [Nat.cast_pow]
    exact latticeMeshBits (P R) snap
  · intro T ht a ha q hq
    obtain ⟨f,hf,_,hprice⟩ := milneCompletePullback extension comparison y T ht a ha q hq
    exact (hprice _ V).symm.trans_le (hcost f hf)

end Q484.Spectral
