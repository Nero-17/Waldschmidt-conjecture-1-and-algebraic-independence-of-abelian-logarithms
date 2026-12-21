import JActualAppCompleteMeshDiameter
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
theorem actualCompleteMeshZero29 [Nontrivial (Fin r)] (b q : ℕ) (ε l u : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (hx : Function.Injective x)
    (scale : ∀ K d, terminalImage (targetImages completeOrdinaryTargetsN6)
      (Subtype.val : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ × ℝ) K d → d ≤ T)
    (ha : M ≤ A) (hL : 0 ≤ L)
    (hM : 0 ≤ M)
    (budget : siteDiameter x * (log (Fintype.card (∀ i, latticeSiteAlphabet P i)) / log 2) ≤ A)
    (main : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost (Fin r) x (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L ∧
      (latticeCellArray c Z ≠ 0 →
        f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c Z) ≤ M))
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    MeshBoundarySample P snap (terminalImage (targetImages completeOrdinaryTargetsN6) Subtype.val) N (b * (R*N)) rate
      (gridUniformCost r R M (A-M) L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  have hmain : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      ∃ D H : ℝ, 0 ≤ D ∧ 0 ≤ H ∧ D = 0-H ∧
      f.cost (Fin r) x (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L+D ∧
      (latticeCellArray c Z ≠ 0 →
        f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c Z) ≤ M+D) := by
    intro f hf
    refine ⟨0,0,le_rfl,le_rfl,(sub_zero _).symm,?_⟩
    simpa only [add_zero] using main f hf
  simpa only [mul_zero, add_zero] using
    actualCompleteMeshDiameter29 c E Z G split b q ε l u he hq hu hl hZ hG x origin hR hδ
      M 0 A L T hl0 hu0 hx scale ha hL hM budget hmain hpos

#print axioms actualCompleteMeshZero29
end
end Q484.Spectral
