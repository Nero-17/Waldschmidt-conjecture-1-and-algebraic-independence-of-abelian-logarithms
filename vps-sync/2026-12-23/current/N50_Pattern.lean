import Q484.Tensor.ProbeDiagonal
import N50_Local
import N50_Regroup
import Q484.Tensor.LatticeProfileRestriction
import Q484.Tensor.ProbeGeometry
import Q484.Spectral.PlacedRestrictionCost

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
noncomputable section

/-- Pull back the contracted boundary to any collection of remaining sites.
The restriction hypothesis is about the actual product, before logarithms. -/
private theorem n50_contract {X O S : Type} [Fintype X] [Fintype O] [DecidableEq O] [Fintype S]
    (p : X → ℝ × ℝ) (site : O → S → X)
    (d : S → Type) [∀ s, Fintype (d s)] (B : O → (∀ s, d s) → ℂ)
    (D : X → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ)
    (cost : O → ℝ) (hc : ∀ o, 0 ≤ cost o)
    (single : ∀ o, geodesicLogBound (p ∘ site o) d (B o) (cost o))
    (F : ∀ x, Fintype (∀ o, incidenceBasis (site o) d x))
    (restriction : ∀ H : OrdinarySystem X, H.value D V ≤ @OrdinarySystem.value X _ H
      (fun x => ∀ o, incidenceBasis (site o) d x) F
      (siteProduct (fun o => incidenceTensor (site o) d (B o)))) :
    geodesicLogBound p D V (∑ o, cost o) := by
  have hsum : 0 ≤ ∑ o, cost o := sum_nonneg (fun o _ => hc o)
  apply (geodesicLogBound_iff _ _ _ hsum).mpr
  intro T ht geo y hy
  have ord : T.ordinary := ht.1
  by_cases hv : V = 0
  · rw [hv,ord.zero]
    exact hsum
  rcases subsingleton_or_nontrivial X with hs|hs
  · obtain ⟨_,_,ne,_⟩ := ht.2
    obtain ⟨z⟩ := ne
    rcases isEmpty_or_nonempty X with h | h
    · have ey : y = fun _ => z := funext fun i => (h.false i).elim
      rw [ey,ord.collapse X z D V hv]
      exact hsum
    · obtain ⟨i⟩ := h
      have ey : y = fun _ => y i := funext fun j => congrArg y (hs.elim j i)
      exact (congrArg (fun q => T.cost X q D V) ey).trans_le
        ((ord.collapse X (y i) D V hv).trans_le hsum)
  obtain ⟨H,a,ha,value,placed⟩ := ord.normal X y
  rw [value D V hv]
  apply placedRestrictionCostWith H site d B D V a cost ha hv F (restriction H)
  intro o ho
  rw [← placed S (site o) d (B o) ho]
  exact (geodesicLogBound_iff _ _ _ (hc o)).mp (single o) T ht geo
    (y ∘ site o) (fun i j => hy _ _)

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}

def n50Free (P : J → FixedPorts r R) (y : ↥(latticeLocations P)) : Prop :=
  ∃ a : J, ∃ i : ↥(P a).sites, y.val ∈ freeChecks R (P a).sites i.val

abbrev N50Sites (P : J → FixedPorts r R) := {y : ↥(latticeLocations P) // n50Free P y}

def n50Restore (P : J → FixedPorts r R)
    (z : ∀ i : N50Sites P, latticeBoundaryAlphabet P i.val) :
    ∀ y, latticeBoundaryAlphabet P y :=
  fun y => if h : n50Free P y then z ⟨y,h⟩ else fun _ _ _ _ => 0

theorem n50_restore_boundary (P : J → FixedPorts r R)
    (z : ∀ y, latticeBoundaryAlphabet P y) :
    n50Restore P (fun i => z i.val) = z := by
  funext y
  unfold n50Restore
  split
  · rfl
  · rename_i h
    funext a k j hj
    exact (h ⟨a,j,hj⟩).elim

/-- Work with abstract alphabets here, so that the cost argument never needs
to reduce the indexed families of checks and signs. -/
private theorem n50_delete {X : Type} [Fintype X]
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (p : X → ℝ × ℝ) (D : X → Type) [∀ i, Fintype (D i)]
    (keep : X → Prop) [DecidablePred keep] (base : ∀ i, D i)
    (V : (∀ i, D i) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (bound : geodesicLogBound p D V M) :
    geodesicLogBound (fun i : Subtype keep => p i.val)
      (fun i => D i.val) (fun z => V (fun y => if h : keep y then z ⟨y,h⟩ else base y)) M := by
  -- Match the generic source type used by eraseAuxiliary1631.
  letI : DecidableEq (Subtype keep) := fun i j => Classical.propDecidable (i = j)
  let q := fun i : Subtype keep => i.val
  let A := fun i : Subtype keep => D i.val
  let W : (∀ i, A i) → ℂ :=
    fun z => V (fun y => if h : keep y then z ⟨y,h⟩ else base y)
  let read : ∀ y, incidenceBasis q A y → D y :=
    fun y z => if h : keep y then z ⟨⟨y,h⟩,rfl⟩ else base y
  apply (eraseAuxiliary1631 extension comparison p q A W hM).mp
  apply (geodesicLogBound_iff _ _ _ hM).mpr
  intro T ht geo y hy
  have ord : T.ordinary := ht.1
  let U := incidenceTensor q A W
  change T.cost X y (incidenceBasis q A) U ≤ M
  by_cases hu : U = 0
  · rw [hu,ord.zero]
    exact hM
  have hv : V ≠ 0 := by
    intro e
    apply hu
    funext z
    exact congrFun e (fun i => if h : keep i then z i ⟨⟨i,h⟩,rfl⟩ else base i)
  rcases subsingleton_or_nontrivial X with hs|hs
  · obtain ⟨_,_,ne,_⟩ := ht.2
    obtain ⟨z⟩ := ne
    rcases isEmpty_or_nonempty X with h | hX
    · have e : y = fun _ => z := funext fun i => (h.false i).elim
      rw [e,ord.collapse X z (incidenceBasis q A) U hu]
      exact hM
    · let i : X := Classical.choice hX
      have e : y = fun _ => y i := funext fun j => congrArg y (hs.elim j i)
      exact (congrArg (fun f => T.cost X f (incidenceBasis q A) U) e).trans_le
        ((ord.collapse X (y i) (incidenceBasis q A) U hu).trans_le hM)
  obtain ⟨H,a,ha,value,_⟩ := ord.normal X y
  have hh := (geodesicLogBound_iff _ _ _ hM).mp bound T ht geo y hy
  rw [value D V hv] at hh
  rw [value (incidenceBasis q A) U hu]
  have pos := zero_lt_one.trans_le (ordinary_one_le U hu (H.value (incidenceBasis q A))
    (H.value (fun _ => Unit)) (H.mono _ _) H.unit)
  have mono : H.value (incidenceBasis q A) U ≤ H.value D V := localReadValue H read V
  exact le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Real.log_le_log pos mono) (Real.log_nonneg (by norm_num))) ha) hh

def n50Entry {g : Fin r → ℝ} (c : PortChoice P g) (V : CellArray c ℝ)
    (z : ∀ i, latticeSiteAlphabet P i) : ℝ :=
  V (latticeCellEquiv c z).1 (latticeCellEquiv c z).2

private theorem n50_split {g : Fin r → ℝ} (c : PortChoice P g) (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ)) :
    originalIndicator (fun j => ((P j).sites : Set (Fin r))) (fun j => ZMod (P j).m)
      (latticeSiteAlphabet P) (probeIncidence P) = n50Entry c Z + n50Entry c G + n50Entry c E := by
  funext z
  have eq : probeTensor c z = ((n50Entry c E z + (n50Entry c Z z + n50Entry c G z) : ℝ) : ℂ) :=
    split (latticeCellEquiv c z).1 (latticeCellEquiv c z).2
  rw [probeDiagonal] at eq
  change (∏ j, portGate (∃ a : ZMod (P j).m, ∀ i (h : i ∈ (P j).sites),
    probeIncidence P i (z i) j h = a)) = _ at eq
  rw [prod_portGate] at eq
  have hiff : (∀ j, ∃ a : ZMod (P j).m, ∀ i (h : i ∈ (P j).sites),
      probeIncidence P i (z i) j h = a) ↔
      ∃ a : ∀ j, ZMod (P j).m, ∀ i j (h : i ∈ (P j).sites),
        probeIncidence P i (z i) j h = a j := by
    constructor
    · intro h
      choose a ha using h
      exact ⟨a,fun i j => ha j i⟩
    · rintro ⟨a,h⟩ j
      exact ⟨a j,fun i => h i j⟩
  rw [hiff] at eq
  simp only [originalIndicator, Pi.add_apply]
  rw [add_comm (n50Entry c Z z + n50Entry c G z)]
  apply Complex.ofReal_injective
  rw [← eq]
  have gate (p : Prop) (dec : Decidable p) :
      ((@ite ℝ p dec 1 0 : ℝ) : ℂ) = portGate p := by
    by_cases h : p <;> simp [portGate, h]
  exact gate _ _

private theorem n50_fixed {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (e : Fin (R * R^(r+2)) ≃ (Fin r → Fin R) × Fin (R^3))
    (E Z G : CellArray c ℝ) (b q : ℕ) (l u : ℝ) (hR : 0 < R)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (hq : 0 < q)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    {U : Type} [Fintype U] (p : Fin r → ℝ × ℝ) (o : Fin r)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound p (latticeSiteAlphabet P) (latticeCellArray c Z) M)
    (origin : ℝ × ℝ) (w : latticeDraw c seq) :
    let N := R^(r+2)
    ∀ t : GridProfile r R l u,
      let A := siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet P i)) / log 2)
      let v := gridCorrection r R l u t
      let budget := (N : ℝ) * (M + (l+u)*A + L*patternEntropy v)
      let V := profileAtChecks c seq e E Z G l u w t
      v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
      geodesicLogBound (latticePhysical P p origin) (latticeBoundaryAlphabet P) V budget ∧
      geodesicLogBound (fun i : N50Sites P => latticePhysical P p origin i.val)
        (fun i => latticeBoundaryAlphabet P i.val) (fun z => V (n50Restore P z)) budget := by
  intro N
  intro t A v budget V
  let : NeZero R := ⟨hR.ne'⟩
  let support := fun a : J => ((P a).sites : Set (Fin r))
  let B := fun a : J => ZMod (P a).m
  have hb (a : J) : 0 < Fintype.card (B a) := Fintype.card_pos
  have sp := n50_split c E Z G split
  have ha : 0 ≤ A := by
    have h := (n50_transport support B hb (latticeSiteAlphabet P) (probeIncidence P)
      (n50Entry c Z) (n50Entry c G) (n50Entry c E) sp b q hq p o 0).1
    unfold A
    simpa only [← Nat.card_eq_fintype_card] using h
  let cell := fun y : Fin r → Fin R =>
    ((t.val y 0).val : ℝ)*M + ((t.val y 1).val + (t.val y 2).val : ℝ)*A +
      L*(log ((sweepLocalWords (Fin (R^3)) (t.val y)).card : ℝ)/log 2)
  have hL := tree.nonneg
  have hc (y) : 0 ≤ cell y / R := by
    let W := sweepLocalWords (Fin (R^3)) (t.val y)
    have hg : 0 ≤ log (W.card : ℝ) := by
      by_cases h : W.card = 0
      · simp [h]
      exact log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
    refine div_nonneg ?_ (Nat.cast_nonneg R)
    unfold cell
    exact add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hM)
      (mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ha))
      (mul_nonneg hL (div_nonneg hg (log_nonneg (by norm_num))))
  have single (y : Fin r → Fin R) :
      geodesicLogBound (latticePhysical P p origin ∘ latticeLocation P y)
        (latticeBlockAlphabet P) (latticeCellBlock c E Z G l u t y) (cell y / R) := by
    let shift := (R:ℝ)⁻¹ • latticePoint p origin (fun i => (y i).val)
    have h := (n50_local extension comparison support B hb (latticeSiteAlphabet P)
      (probeIncidence P) (n50Entry c Z) (n50Entry c G) (n50Entry c E) sp b q hq p o
      j x hj tree hM hz hR t y shift).2
    have pos : latticePhysical P p origin ∘ latticeLocation P y =
        fun i => shift + (R:ℝ)⁻¹ • p i := funext (probePhysical P p origin y)
    have fam : latticeCellFamily c E Z G y =
        fun _ : Fin (R^3) => fun a : Fin 3 => fun z =>
          ((if a = 1 then n50Entry c E z else if a = 2 then n50Entry c G z
            else n50Entry c Z z : ℝ) : ℂ) := by
      funext k a z
      unfold latticeCellFamily
      split_ifs <;> rfl
    rw [pos]
    unfold latticeCellBlock
    rw [fam]
    unfold cell A
    simpa only [← Nat.card_eq_fintype_card] using h
  have sum := sweepProfileCost t cell R r M A L (by simp) (by simp) hR hM ha hL
    (fun _ => le_rfl)
  have total : (∑ y, cell y / R) ≤ budget := by
    unfold budget N
    rw [Nat.cast_pow]
    exact sum.2.2
  have bound : geodesicLogBound (latticePhysical P p origin) (latticeBoundaryAlphabet P) V
      (∑ y, cell y / R) :=
    n50_contract (latticePhysical P p origin) (latticeLocation P) (latticeBlockAlphabet P)
      (latticeCellBlock c E Z G l u t) (latticeBoundaryAlphabet P) V (fun y => cell y / R)
      hc single (fun y => inferInstanceAs
        (Fintype (∀ a, incidenceBasis (latticeLocation P a) (latticeBlockAlphabet P) y)))
      (latticeProfileRestriction c seq e E Z G l u w t)
  have finalBound : geodesicLogBound (latticePhysical P p origin) (latticeBoundaryAlphabet P) V
      budget := fun T hT geo f hf => (bound T hT geo f hf).trans (WithBot.coe_le_coe.mpr total)
  exact ⟨sum.1,sum.2.1,finalBound,n50_delete extension comparison (latticePhysical P p origin)
    (latticeBoundaryAlphabet P) (n50Free P) (fun _ _ _ _ _ => 0) V
    ((sum_nonneg fun y _ => hc y).trans total) finalBound⟩


theorem n50_pattern {r R n : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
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
    (origin : ℝ × ℝ) :
    let N := R^(r+2)
    let C := ∑ a, ((P a).sites.card : ℝ) * r * Real.logb 2 (P a).m
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
    Tendsto rate atTop atTop ∧
    ∃ w : latticeDraw c seq, (∀ x y,
      ((latticeKeptValue c seq e E Z G l u w x y : ℝ) : ℂ) =
        (∑ t : GridProfile r R l u, ∑ i : latticeFillings (chamberPorts P c),
          (latticeSignedCoeff (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) x y i : ℂ) *
          ∏ o, latticeProfileCell c E Z G l u t i o) ∧
      ∃ p z : ℤ,
      latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
        (latticeSignBits c seq w) y x =
        ((latticeKeptValue c seq e E Z G l u w x y +
          2 ^ ⌈(u*q-(1-u)*b) * ((R*N : ℕ) : ℝ)⌉₊ * (p : ℝ) +
          (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
      |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate R) * N)) ∧
    ∀ t : GridProfile r R l u,
      let A := siteDiameter p * (log (Fintype.card (∀ i, latticeSiteAlphabet P i)) / log 2)
      let v := gridCorrection r R l u t
      let budget := (N : ℝ) * (M + (l+u)*A + L*patternEntropy v)
      let V := profileAtChecks c seq e E Z G l u w t
      v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
      geodesicLogBound (latticePhysical P p origin) (latticeBoundaryAlphabet P) V budget ∧
      geodesicLogBound (fun i : N50Sites P => latticePhysical P p origin i.val)
        (fun i => latticeBoundaryAlphabet P i.val) (fun z => V (n50Restore P z)) budget := by
  intro N C rate
  obtain ⟨ht,w,hw⟩ := n50_regroup c seq ord e E Z G b q ε l u hR split he hq hu hl hZ hG
  exact ⟨ht,w,hw,n50_fixed c seq e E Z G b q l u hR split hq extension comparison
    p o j x hj tree hM hz origin w⟩

end
#print axioms n50_restore_boundary
#print axioms n50_pattern
end Q484.Spectral
