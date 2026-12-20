import Q484.JointCrystal.ManyNodeActiveIdeal
import Q484.SingleCrystal.ChainPairedChosen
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
theorem manyNodePairedActive {K S T : Type} [Field K] [NumberField K]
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
    ∀ (U : S ⊕ T → Matrix (FullGrid (Fin 2) N × ↥L) (FullGrid (Fin 2) N × ↥L) K)
      (src : S ⊕ T → (Fin d → ZMod N) → FullGrid (Fin 2) N)
      (b : S ⊕ T → FullGrid (Fin 2) N → (Fin d → ℕ) → ℂ)
      (bad : S ⊕ T → ℕ),
    (∀ i, ∃ t, base i = shiftedJet L idx 1 t) →
    (∀ i y x, (idx y).1 = (idx x).1 →
      base i y x = U i (src i (idx y).1,(idx y).2) (src i (idx y).1,(idx x).2)) →
    (∀ i, ∃ t, U i = shiftedJet L (Equiv.refl _) 1 t) →
    (∀ i, ∃ H E, (U i).map τ = shiftedJet L (Equiv.refl _) 1 (b i) + H + E ∧
      H.rank ≤ bad i * L.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∀ i, bad i * ⌊R⌋₊^40 ≤ Fintype.card (FullGrid (Fin 2) N)) →
    (∀ i, ∃ (W : Type) (_ : Fintype W) (f : (Fin d → ZMod N) ≃ W × FullGrid (Fin 2) N),
      ∀ y, (f y).2 = src i y) →
    (∀ l v, Int.natAbs v ≤ m → ∀ y : G,
      b (pick l v) (src (pick l v) y.toAdd) = stationJetCoeff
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
  intro L idx base U src b bad jet block uJet decomp bound split coeff rows i
  obtain ⟨W,fw,f,hf⟩ := split i
  obtain ⟨H,E,he,hr,herr⟩ := curveJetPullError L idx f (src i) hf (U i) (base i)
    (jet i) (block i) τ (b i) hε (decomp i) (uJet i)
  have hc : Fintype.card G = Fintype.card W * Fintype.card (FullGrid (Fin 2) N) :=
    (Fintype.card_congr (Multiplicative.toAdd.trans f)).trans (Fintype.card_prod _ _)
  have hpos : 0 < ⌊R⌋₊^40 := pow_pos (Nat.floor_pos.mpr hR) _
  refine ⟨input,(Nat.div_mul_le_self _ _).trans (by omega),H,E,?_,?_,herr⟩
  · rw [manyNodeActiveIdeal e p z a M hM D κ τ ζ hζ χ hχ J]
    exact he.trans (congrArg (fun t => t + H + E) (manyNodeShiftLetter J
      (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective _ _ _
      (coeff _ _ (manyNodeActiveBound p z a hz))))
  · rw [← mul_assoc] at hr
    refine hr.trans (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hpos).mpr ?_))
    rw [hc,mul_assoc]
    exact Nat.mul_le_mul_left _ (bound i)

#print axioms manyNodePairedActive
end
end Q484.JointCrystal
