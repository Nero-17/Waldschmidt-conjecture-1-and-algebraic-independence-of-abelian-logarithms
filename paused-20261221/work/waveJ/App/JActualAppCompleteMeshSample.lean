import JActualAppCompleteMeshLift
import Q484.Spectral.LatticeProbeSample
namespace Q484.Spectral
open Real Finset Q484.Tensor Q484.OneEquation
noncomputable section
open Q484.Unnumbered20
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 3200000 in
theorem actualCompleteMeshSample29 [Nontrivial (Fin r)] (b q : ℕ) (ε l u : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (hx : Function.Injective x)
    (scale : ∀ K d, terminalImage (targetImages completeOrdinaryTargetsN6)
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d → d ≤ T)
    (cells : ∀ (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ),
      (∀ o, terminalImage (targetImages completeOrdinaryTargetsN6) x (Q o) (t o)) →
      ∀ p : GridProfile r R l u,
        (∑ o, sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R) ≤
          gridAllowance r R (M+3*W) (A-M) L l u 0 0 p)
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    MeshBoundarySample P snap (terminalImage (targetImages completeOrdinaryTargetsN6) Subtype.val) N (b * (R*N)) rate
      (gridUniformCost r R (M+3*W) (A-M) L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  obtain ⟨_,_,lift⟩ := actualCompleteMeshLift29 x origin hx hδ
  refine latticeProbeSample c E Z G split b q ε l u he hq hu hl hZ hG
    x origin hR hδ M W A L T hl0 hu0
    (terminalImage (targetImages completeOrdinaryTargetsN6) Subtype.val) ?_ hpos
  intro K d hd
  obtain ⟨H,Q,t,a,ha,hd',localTests,rescale,move⟩ := lift P hR K d hd
  exact ⟨H,Q,t,a,ha,⟨hd'.1,scale K d hd⟩,cells Q t localTests,rescale,move⟩

#print axioms actualCompleteMeshSample29
end
end Q484.Spectral
