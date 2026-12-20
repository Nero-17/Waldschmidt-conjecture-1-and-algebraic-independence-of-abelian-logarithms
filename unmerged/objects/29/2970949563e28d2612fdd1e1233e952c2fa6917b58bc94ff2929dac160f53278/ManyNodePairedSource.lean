import Q484.JointCrystal.ManyNodePairedSplit
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Q484.MovingCompare
variable {β : Type} [DecidableEq β] {d k r N : ℕ} [NeZero N]
  (e : Fin r ≃ Fin k × β × Fin d) (p : Fin k → β × Fin d) (z : Fin k → ℤ)
  (a : Fin k × β)

local notation "G" => Multiplicative (Fin d → ZMod N)
open Q484.Crystal Q484.Height Q484.Upper
theorem manyNodePairedSource {I : Type} [LinearOrder I] (h : Fin d ≃ Col I (PairIndex I)) {K S T : Type} [Field K] [NumberField K]
    (M : Fin k × β → Matrix (Fin d) (Fin d) (ZMod N)) (hM : ∀ i, IsUnit (M i))
    (D : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (κ : Fin k × β → (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : Fin k × β → K)
    (hζ : ∀ i, τ (ζ i) = ZMod.stdAddChar (κ i).val)
    (χ : Fin k × β → G → G →* Kˣ)
    (hχ : ∀ i x y, (χ i x y : K) = ζ i ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (J m exponent c : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (X : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (Y : T → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (input : Nonempty (CurveShiftInput m exponent c R (Sum.elim X Y)))
    (pick : Fin d → ℤ → S ⊕ T) {ε : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ i, (z i).natAbs ≤ m) :
    let L := jetIndices d J
    let idx := manyNodeJetOrder J (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let base := Sum.elim X Y
    ∀ (mark : S → Option I)
      (U : S → Matrix (FullGrid (Fin 2) N × ↥L) (FullGrid (Fin 2) N × ↥L) K)
      (V : T → Matrix (FullGrid (Fin 2) N × ↥L) (FullGrid (Fin 2) N × ↥L) K)
      (b : S → FullGrid (Fin 2) N → (Fin d → ℕ) → ℂ)
      (c' : T → FullGrid (Fin 2) N → (Fin d → ℕ) → ℂ)
      (bad : S → ℕ) (bad' : T → ℕ),
    let src := fun s => manyNodeGridSource (N := N) h (mark s)
    let src' := fun _ : T => curvePureSource (N := N) (h.trans manyNodeSwap) ()
    (∀ i, ∃ t, X i = shiftedJet L idx 1 t) →
    (∀ i y x, (idx y).1 = (idx x).1 →
      X i y x = U i (src i (idx y).1,(idx y).2) (src i (idx y).1,(idx x).2)) →
    (∀ i, ∃ t, U i = shiftedJet L (Equiv.refl _) 1 t) →
    (∀ i, ∃ H E, (U i).map τ = shiftedJet L (Equiv.refl _) 1 (b i) + H + E ∧
      H.rank ≤ bad i * L.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∀ i, bad i * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin 2) N)) →
    (∀ i, ∃ t, Y i = shiftedJet L idx 1 t) →
    (∀ i y x, (idx y).1 = (idx x).1 →
      Y i y x = V i (src' i (idx y).1,(idx y).2) (src' i (idx y).1,(idx x).2)) →
    (∀ i, ∃ t, V i = shiftedJet L (Equiv.refl _) 1 t) →
    (∀ i, ∃ H E, (V i).map τ = shiftedJet L (Equiv.refl _) 1 (c' i) + H + E ∧
      H.rank ≤ bad' i * L.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∀ i, bad' i * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin 2) N)) →
    (∀ l v, Int.natAbs v ≤ m → ∀ y : G,
      Sum.elim b c' (pick l v) (Sum.elim src src' (pick l v) y.toAdd) = stationJetCoeff
      (manyNodeAxisPhase (M a) (hM a) (fun _ => v) l)
      (fun _ => manyNodeAxisFlow (D a) (fun _ => v) l) y) →
    let rows := Fintype.card G / ⌊R⌋₊^40
    let i := pick (p a.1).2 (manyNodeActiveValue p z a)
    Nonempty (CurveShiftInput m exponent c R base) ∧
    rows * ⌊R⌋₊^40 ≤ 2 * Fintype.card G ∧
    ∃ H E, (base i).map τ =
      globalShiftIdeal τ J χ (fun i => curveBoxDual (M i) (hM i) (κ i))
        (fun i => curveBoxDual_bijective (M i) (hM i) (κ i)) D e
        (activeShift (activeEmbedding e p) z) a + H + E ∧
      H.rank ≤ rows * L.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro L idx base mark U V b c' bad bad' src src'
  intro jet block uj decomp bound jet' block' uj' decomp' bound' coeff
  exact manyNodePairedActive e p z a M hM D κ τ ζ hζ χ hχ J m exponent c R hR X Y input
    pick hε hz (Sum.elim U V) (Sum.elim src src') (Sum.elim b c') (Sum.elim bad bad')
    (Sum.rec jet jet') (Sum.rec block block') (Sum.rec uj uj') (Sum.rec decomp decomp')
    (Sum.rec bound bound') (manyNodePairedSplit h mark) coeff

#print axioms manyNodePairedSource
end
end Q484.JointCrystal
