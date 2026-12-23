import Q484.Tensor.ProbeOriginalData
import Q484.Tensor.ProbeOriginalNatural
import JScaleTargetNetwork

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter
open scoped Classical
attribute [local instance] FixedPorts.positive
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem n50_apply_original {r R : ℕ} [Nontrivial (Fin r)]
    {S J : Type} [Fintype S] [Fintype J] (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    {g : Fin r → ℝ} (c : PortChoice (originalPorts R e support A ha) g)
    (p : Fin r → ℝ × ℝ) (hp : Function.Injective p) (Z : (∀ i, D i) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hz : geodesicLogBound (p ∘ e) D (fun i => (Z i : ℂ)) M) :
    geodesicLogBound p (latticeSiteAlphabet (originalPorts R e support A ha))
      (latticeCellArray c (probeOriginal c (originalMatrixEquiv R e support A ha D read c) Z)) M := by
  let decode := (originalEquiv R e support A ha D read).symm
  have cell : latticeCellArray c (probeOriginal c (originalMatrixEquiv R e support A ha D read c) Z) =
      fun z => (Z (decode z) : ℂ) := by
    funext z
    change (Z (decode ((latticeCellEquiv c).symm (latticeCellEquiv c z))) : ℂ) = _
    rw [Equiv.symm_apply_apply]
  rw [cell]
  apply (geodesicLogBound_iff _ _ _ hM).mpr
  intro T ht geo y hy
  have ordinary : T.ordinary := ht.1
  by_cases hZ : Z = 0
  · subst Z
    simp only [Pi.zero_apply, Complex.ofReal_zero]
    exact (ordinary.zero (Fin r) y (latticeSiteAlphabet (originalPorts R e support A ha))).trans_le hM
  have onOriginal := (geodesicLogBound_iff _ _ _ hM).mp hz T ht geo
    (y ∘ e) (fun i j => hy (e i) (e j))
  obtain ⟨Q,t,ht₀,hval,hplaced⟩ := ordinary.normal (Fin r) y
  let f := y ∘ Function.invFun p
  have extend : f ∘ p = y := funext fun i =>
    congrArg y (Function.leftInverse_invFun hp i)
  let pulled : ProbeGlobalCost := fun I _ x B _ V => T.cost I (f ∘ x) B V
  have normal : ProbeNormal pulled p Q t := by
    refine ⟨ht₀,?_,?_⟩
    · intro B _ V hV
      change T.cost (Fin r) (f ∘ p) B V = _
      rw [extend]
      exact hval B V hV
    · intro I _ k B _ V hV
      change T.cost I ((f ∘ p) ∘ k) B V = _
      rw [extend]
      exact hplaced I k B V hV
  have transfer := probeOriginalNatural R e support A ha D read
    (p := p ∘ e) (x := p) (fun _ => rfl) normal Z hZ
  change T.cost (Fin r) (f ∘ p) (latticeSiteAlphabet (originalPorts R e support A ha)) (fun z => (Z (decode z) : ℂ)) =
    T.cost S ((f ∘ p) ∘ e) D (fun i => (Z i : ℂ)) at transfer
  rw [extend] at transfer
  exact transfer.trans_le onOriginal

#print axioms n50_apply_original
end Q484.Spectral
