import JActualAppCompleteMeshSelector
import Q484.Spectral.SweepProbeSelector
namespace Q484.Spectral
open Real Finset Q484.Tensor Q484.OneEquation
noncomputable section
open Q484.Unnumbered20
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem localCompleteSelector29 {C I S : Type} [Fintype C] [Fintype I] [Fintype S]
    {l u : ℝ} (p : ↥(sweepProfiles C I l u)) (o : C)
    (B : S → Type) [instB : ∀ s, Fintype (B s)]
    (V : C → I → Fin 3 → (∀ s, B s) → ℂ)
    (Q : OrdinarySystem S) (t : ℝ) (f : ProbeImage) (x : S → ℝ × ℝ)
    (normal : ProbeNormal f.cost x Q t) (M A L D H : ℝ)
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (hH : 0 ≤ H)
    (ht : t ≤ L+D)
    (cell : ∀ i j, V o i j ≠ 0 → f.cost S x B (V o i j) ≤
      if j = 0 then M+D else A+D) :
    sweepCellValue p (fun _ => Q) B V (fun _ => t) o ≤
      ((p.val o 0).val : ℝ) * (M+D) +
      ((p.val o 1).val + (p.val o 2).val : ℝ) * (A+D) +
      (L+D) * (log ((sweepLocalWords I (p.val o)).card : ℝ) / log 2) +
      3 * (Fintype.card I : ℝ) * H := by
  have single : ∀ i j, V o i j ≠ 0 →
      t * (log (Q.value B (V o i j)) / log 2) ≤ if j = 0 then M+D else A+D := by
    intro i j hne
    exact (normal.value B (V o i j) hne).symm.trans_le (cell i j hne)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases hn : ∑ z ∈ sweepLocalWords I (p.val o), sweepCellTensor B (V o) z = 0
  · unfold sweepCellValue
    rw [hn, Q.zero, Real.log_zero, zero_div, mul_zero]
    have hlog := (sweepProbeLog p o).1
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) hlog)
  · exact sweepCellSelector Q B (V o) (sweepLocalWords I (p.val o)) (p.val o)
      t (L+D) (M+D) (A+D) normal.nonneg ht (fun _ hz => (mem_filter.mp hz).2) single hn

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 3200000 in
theorem actualCompleteMeshSingle29 [Nontrivial (Fin r)] (b q : ℕ) (ε l u : ℝ)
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
    (ha : M ≤ A) (hL : 0 ≤ L)
    (hM : 0 ≤ M)
    (single : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      ∃ D H : ℝ, 0 ≤ D ∧ 0 ≤ H ∧ D = W-H ∧
      f.cost (Fin r) x (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L+D ∧
      ∀ o i j, latticeCellFamily c E Z G o i j ≠ 0 →
        f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellFamily c E Z G o i j) ≤
          if j = 0 then M+D else A+D)
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    MeshBoundarySample P snap (terminalImage (targetImages completeOrdinaryTargetsN6) Subtype.val) N (b * (R*N)) rate
      (gridUniformCost r R (M+3*W) (A-M) L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  refine actualCompleteMeshSelector29 c E Z G split b q ε l u he hq hu hl hZ hG x origin hR hδ
    M W A L T hl0 hu0 hx scale ha hL ?_ hpos
  rintro Q t ⟨f,hf,normal⟩
  obtain ⟨D,H,hD,hH,hDH,hs,hcell⟩ := single f hf
  have ht := (normal.selector rfl).trans_le hs
  refine ⟨D,H,hD,hDH,?_⟩
  intro p o
  exact localCompleteSelector29 p o (latticeSiteAlphabet P)
    (instB := fun i => inferInstance) (latticeCellFamily c E Z G)
    Q t f x normal M A L D H hM (hM.trans ha) hL hD hH ht (hcell o)

#print axioms actualCompleteMeshSingle29
end
end Q484.Spectral
