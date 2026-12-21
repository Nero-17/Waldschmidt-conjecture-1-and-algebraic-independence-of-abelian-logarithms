import JActualMilneTerminalLimit
import Q484.Spectral.LatticeMeshBits
import Q484.Spectral.ChamberImageSequence
namespace Q484.Spectral
open Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1400000

theorem milneImageToTerminal {r R : ℕ} {J : Type} [Fintype J]
    {P : ∀ R, J → FixedPorts r R} {x : Fin r → ℝ × ℝ} {i : J → Bool × ℝ → Fin r}
    (H : MeshChamberData P x direction i) {S : Type} [Fintype S] (y : S → ℝ × ℝ)
    (snap : ↥(latticeLocations (P R)) → S) {h : ℕ} {rate cost : ℝ}
    (hc : 0 ≤ cost) (hrate : 2 ≤ rate * ((R^(r+2):ℕ):ℝ))
    (hs : MeshImageSample (targetImages ordinaryTargets) y (P R) snap (R^(r+2)) h rate cost) :
    terminalSample ordinaryTargets H y R snap (R^(r+2)) h rate cost
      (∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) := by
  obtain ⟨Y,V,hY,hsign,hbij,happrox,hcost⟩ := hs
  refine ⟨hc,?_,Y,V,hY,approximation_nonzero hY hsign happrox hrate,hsign,
    fun d hd => hbij (H.choice R d hd),happrox,?_⟩
  · rw [Nat.cast_pow]
    exact latticeMeshBits (P R) snap
  · intro T ht a ha q hq
    obtain ⟨p,hp,hs⟩ := ImageTarget.kirszbraun.extension ht.2 S y a ha q hq
    obtain ⟨f,hf⟩ := targetPullback T ht.1 a ha p hs
    have hle := hcost f ⟨T,ht,a,p,hf⟩
    rw [hf.value,hp] at hle
    exact hle

end Q484.Spectral
