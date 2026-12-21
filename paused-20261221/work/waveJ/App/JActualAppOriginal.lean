import JActualMilneCompleteThreshold
import Q484.Tensor.ProbeOriginalData
import Q484.Tensor.ProbeOriginalNatural
import Q484.Spectral.DirectionChoice

namespace Q484.Spectral
open Q484.Unnumbered20 Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem actualOriginal29 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {S J : Type} [Fintype S] [Fintype J]
    (e : S ↪ Fin r) (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ) (hp : ∀ j, x (e j) = p j)
    (hx : Function.Injective x)
    (Z G : (∀ j, D j) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M A L : ℝ) (hq : 0 < q) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (budget : siteDiameter x * (log (Fintype.card (∀ j, D j)) / log 2) ≤ A)
    (main : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost (Fin r) x (fun j => j ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L ∧
      f.cost S p D (fun z => (Z z : ℂ)) ≤ M) :
    let Y := originalIndicator support B D read
    let ε := frob (Y-Z-G) / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 → (∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)) ≤
      M + ρ * A + L * patternEntropy ρ := by
  intro Y ε ρ hrho
  choose i hi hmem hmax using fun j => directionChoice
    (fun d k => direction d (x k)) (fun k => direction_measurable (x k))
    (originalPorts 0 e support B hb j).sites (originalPorts_nonempty 0 e support B hb hs j)
  have H : MeshChamberData (fun R => originalPorts R e support B hb) x direction i :=
    ⟨fun _ _ => rfl,hx,hmem,hmax⟩
  have geom := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  let data := probeOriginalData e support B hb hs D read p x (fun j => (j.val : ℝ))
    (fun j k h => Fin.ext (Nat.cast_injective h)) Z G b q hZ hG
    (targetImages completeOrdinaryTargetsN6) (by
      intro R f hf V hV
      obtain ⟨Q,t,hn⟩ := geom.normal f hf _ x
      exact (probeOriginalNatural R e support B hb D read hp hn V hV).le)
  have he : 0 ≤ ε := by unfold ε frob; positivity
  refine milneCompleteThreshold extension comparison boundary
    (fun R => originalPorts R e support B hb) x 0 i H hi (fun _ _ => rfl) ?_
    b q ε M A L hq he hM ha hL hrho ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.coe_image, originalPorts_coordinates 0 e support B hb p x hp j]
    rfl
  · intro R _
    refine ⟨data.g,data.c R,data.E R,data.Z R,data.G R,data.split R,data.error R,
      data.den R,data.divisible R,?_,?_⟩
    · rw [← Fintype.card_congr (originalEquiv R e support B hb D read)]
      exact budget
    · intro f hf
      refine ⟨(main f hf).1,fun hz => ?_⟩
      have hne : data.Z R ≠ 0 := by
        intro h
        apply hz
        rw [h]
        funext z
        simp [latticeCellArray]
      exact ((data.read R f hf).2.1 hne).trans (main f hf).2

#print axioms actualOriginal29
end Q484.Spectral
