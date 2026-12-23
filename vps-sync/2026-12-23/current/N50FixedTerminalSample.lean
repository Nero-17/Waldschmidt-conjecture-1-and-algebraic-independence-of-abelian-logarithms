import JOrdinaryAppLift
import N50_FluxLemma
import N50_MeshFlux
import N50_MeshCost
import N50_Entropy
import N50FixedDrawErrors
import Q484.Spectral.LatticeHeightRate
import Q484.Spectral.LatticeMeshBits
import Q484.Spectral.LatticeInputSize
import Q484.Spectral.SweepOrder
import Q484.Spectral.DirectionChoice
import Q484.Spectral.GridUniformNonneg
import Q484.Tensor.ProbeOriginalNatural
import Q484.Tensor.ProbeOriginalData

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical Topology
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
noncomputable section

private theorem n50_apply_price (ext : atg33Placement25) (comparison : atg34Comparison25)
    {S : Type} [Fintype S] (x : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    (B : ℝ) (hb : geodesicCostBound x D V B) :
    ∀ T ∈ n6CompleteTargets, ∀ y : S → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength (x i) (x j)) →
      T.cost S y D V ≤ B := by
  let d := fun i j => cartesianLength (x i) (x j)
  exact (ordinaryUniformBoundIff ext comparison d D V B).mpr
    ((geodesicUniformBoundIff ext comparison d D V B).mp hb)

private theorem n50_apply_reindex {X Y : Type} (e : X ≃ Y) (f : X → ℂ) (g : Y → ℂ)
    (h : ∀ x, g (e x) = f x) : g = fun y => f (e.symm y) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply]
  exact h x

private theorem n50_mesh_identify {r R : ℕ} {J S : Type} [Fintype J]
    {P : J → FixedPorts r R} {g : Fin r → ℝ} (c : PortChoice P g)
    (snap : ↥(latticeLocations P) → S)
    (kept : latticeOutputs (chamberPorts P c) → latticeInputs (chamberPorts P c) → ℂ)
    (W : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet P) s) → ℂ)
    (entry : ∀ z, W (incidenceEquiv snap (latticeBoundaryAlphabet P) z) =
      kept ((latticeLocalOutputs c).symm z).1 ((latticeLocalOutputs c).symm z).2) :
    W = gridReindex (latticeMeshEquiv c snap) kept := by
  rw [latticeMeshReindex]
  exact n50_apply_reindex (incidenceEquiv snap (latticeBoundaryAlphabet P))
    (gridReindex (latticeLocatedEquiv c) kept) W entry


/- A concrete sweep mesh and an abstract mesh can enumerate the fibres
differently. Transport the price without unfolding those enumerations. -/
private theorem n50_price_transport {S : Type} [Fintype S]
    (pts : S → ℝ × ℝ) (D : S → Type) (V W : (∀ s, D s) → ℂ) (cost : ℝ)
    (eq : W = V) (a : ∀ s, Fintype (D s))
    (bound : @geodesicCostBound S inferInstance pts D a W cost) :
    ∀ b : ∀ s, Fintype (D s), @geodesicCostBound S inferInstance pts D b V cost := by
  intro b
  have hab : a = b := funext fun i => Subsingleton.elim (a i) (b i)
  subst b
  subst W
  exact bound

private theorem n50_install_sample {r R : ℕ} {J S : Type} [Fintype J] [Fintype S]
    {P : ∀ R, J → FixedPorts r R} {p : Fin r → ℝ × ℝ}
    {star : J → Bool × ℝ → Fin r} (H : MeshChamberData P p direction star)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (pts : S → ℝ × ℝ) (snap : ↥(latticeLocations (P R)) → S)
    (N h : ℕ) (rate total C₀ : ℝ) (positive : 0 ≤ total)
    (mass : (∑ y : ↥(latticeLocations (P R)),
      log (Fintype.card (latticeBoundaryAlphabet (P R) y)) / log 2) ≤ C₀ * N)
    (Y V : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ)
    (draw : Y ≠ 0 ∧ V ≠ 0 ∧ (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
      (∀ {f : Fin r → ℝ} (d : PortChoice (P R) f),
        Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
      ∀ z, ∃ m t : ℤ, Y z = V z + ((2 ^ ⌈rate * N⌉₊ * (m : ℝ) : ℝ) : ℂ) +
        (((t : ℝ) / 2 ^ h : ℝ) : ℂ) ∧
        |(t : ℝ) / 2 ^ h| ≤ (2 : ℝ)^(-(rate * N)))
    (bound : ∀ a : ∀ s, Fintype (incidenceBasis snap (latticeBoundaryAlphabet (P R)) s),
      @geodesicCostBound S inferInstance pts (incidenceBasis snap (latticeBoundaryAlphabet (P R))) a V total) :
    unitTerminalSample n6CompleteTargets H pts R snap N h rate total C₀ := by
  letI : ∀ i, Nonempty (latticeBoundaryAlphabet (P R) i) := fun _ => ⟨fun _ _ _ _ => 0⟩
  have bits := (incidenceBasisBits snap (latticeBoundaryAlphabet (P R))).le.trans mass
  exact ⟨positive, bits, Y, V, draw.1, draw.2.1, draw.2.2.1,
    fun d hd => H.support (R := R) (snap := snap) Y draw.2.2.2.1 d hd,
    draw.2.2.2.2, n50_apply_price extension comparison pts
      (incidenceBasis snap (latticeBoundaryAlphabet (P R))) V total (bound _)⟩

/- Eliminate the profile sum while the sweep length is an abstract index.
Both the integer remainder and the price below are projections of one draw. -/
private theorem n50_priced_draw {r R n : ℕ} {J : Type} [Fintype J]
    {P : J → FixedPorts r R} {g : Fin r → ℝ} (c : PortChoice P g)
    (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    {U : Type} [Fintype U] (p : Fin r → ℝ × ℝ) (o : Fin r)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p (latticeSiteAlphabet P) (latticeCellArray c Z) M)
    (origin : ℝ × ℝ) {δ T C₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C₀)
    (meshTree : TreeSpan (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
      Set.univ T)
    (mass : (∑ y : ↥(latticeLocations P), log (Fintype.card (latticeBoundaryAlphabet P y)) /
          log 2) ≤ C₀ * (R:ℝ)^(r+2))
    (B : ℝ) (hB : 0 ≤ B)
    (major : ∀ t : GridProfile r R l u, ((R^(r+2) : ℕ) : ℝ) *
      (M + (l+u)*(siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet P i)) / log 2)) +
        L*patternEntropy (gridCorrection r R l u t)) ≤ B) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    let snap := latticeMeshMap P p origin hR hδ
    let D := incidenceBasis snap (latticeBoundaryAlphabet P)
    let S := ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ)
    ∃ w : latticeDraw c seq, (∀ x y, ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N)) ∧
      ∀ a : ∀ i, Fintype (D i), @geodesicCostBound S inferInstance Subtype.val D a
        (gridReindex (latticeMeshEquiv c snap) (latticeKeptMatrix c seq e E Z G l u w))
        (B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R) := by
  intro N C rate snap D S
  obtain ⟨w, hw⟩ := (n50_mesh_cost c seq ord e E Z G b q ε l u hR
    split he hq hu hl hZ hG extension comparison p o j x hj tree hM hz origin hδ hc meshTree mass).2
  let kept := latticeKeptMatrix c seq e E Z G l u w
  let V := gridReindex (latticeMeshEquiv c snap) kept
  let W := ∑ t : GridProfile r R l u,
    incidenceTensor snap (latticeBoundaryAlphabet P) (profileAtChecks c seq e E Z G l u w t)
  let pts := fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val
  let total := B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R
  have same : W = V := n50_mesh_identify c snap kept W hw.2.1
  have price := hw.2.2.2.2.2 B hB major
  exact ⟨w, fun x y => (hw.1 x y).2,
    n50_price_transport pts D V W total same _ price⟩

theorem n50_apply_sample {r R : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) {g : Fin r → ℝ} (c : PortChoice (P R) g)
    (E Z G : CellArray c ℝ) (b q : ℕ) (ε l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    {U : Type} [Fintype U] (p : Fin r → ℝ × ℝ) (o : Fin r)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p (latticeSiteAlphabet (P R)) (latticeCellArray c Z) M)
    (origin : ℝ × ℝ) {δ T C₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ C₀)
    (meshTree : TreeSpan (fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val)
      Set.univ T)
    (mass : (∑ y : ↥(latticeLocations (P R)), log (Fintype.card (latticeBoundaryAlphabet (P R) y)) /
          log 2) ≤ C₀ * (R:ℝ)^(r+2))
    {star : J → Bool × ℝ → Fin r} (H : MeshChamberData P p direction star)
    (B : ℝ) (hB : 0 ≤ B)
    (major : ∀ t : GridProfile r R l u, ((R^(r+2) : ℕ) : ℝ) *
      (M + (l+u)*(siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet (P R) i)) / log 2)) +
        L*patternEntropy (gridCorrection r R l u t)) ≤ B) :
    let N := R^(r+2)
    let C := ∑ a, ((P R a).sites.card : ℝ) * r * Real.logb 2 (P R a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    0 < rate R * N →
    unitTerminalSample n6CompleteTargets H Subtype.val R
      (latticeMeshMap (P R) p origin hR hδ) N (b*(R*N)) (rate R)
      (B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R) C₀ := by
  intro N C rate ha
  let snap := latticeMeshMap (P R) p origin hR hδ
  let D := latticeBoundaryAlphabet (P R)
  have massN : (∑ y : ↥(latticeLocations (P R)), log (Fintype.card (D y)) / log 2) ≤ C₀ * N := by
    rw [show (N : ℝ) = (R : ℝ)^(r+2) from Nat.cast_pow _ _]
    exact mass
  have charge : 0 ≤ n50Charge r T R := by
    have h1 : (1:ℝ) ≤ ((R:ℝ)^3 + 1) ^ (3 * R^r) :=
      one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    exact mul_nonneg meshTree.nonneg (div_nonneg (log_nonneg h1) (log_nonneg (by norm_num)))
  obtain ⟨seq,ord⟩ := sweepOrder c
  let e := latticeBoxEquiv R r
  obtain ⟨w, rem, price⟩ := n50_priced_draw c seq ord e E Z G b q ε l u hR
    split he hq hu hl hZ hG extension comparison p o j x hj tree hM hz origin hδ hc meshTree mass B hB major
  let Y := latticeMeshExact c seq w (latticeSignBits c seq w) snap
  let kept := latticeKeptMatrix c seq e E Z G l u w
  let V := gridReindex (latticeMeshEquiv c snap) kept
  let pts := fun i : ↥(sweepMesh (‖origin‖ + ∑ j, ‖p j‖) δ) => i.val
  let total := B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R
  have pos : 0 ≤ total := add_nonneg (add_nonneg hB
    (mul_nonneg (mul_nonneg (by norm_num) hδ.le)
      (mul_nonneg hc (pow_nonneg (Nat.cast_nonneg R) _)))) charge
  exact n50_install_sample (P := P) (R := R) H extension comparison pts snap N
    (b*(R*N)) (rate R) total C₀ pos massN Y V
    (n50_fixed_draw_errors c seq e E Z G b q ε l u w ha rem snap) price

#print axioms n50_apply_sample
end
end Q484.Spectral
