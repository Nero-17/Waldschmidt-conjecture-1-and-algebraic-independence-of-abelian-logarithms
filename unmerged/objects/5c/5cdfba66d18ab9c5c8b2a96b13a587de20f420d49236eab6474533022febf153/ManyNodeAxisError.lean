import Q484.JointCrystal.ManyNodeActualError
import Q484.JointCrystal.ManyNodeFixedError
import Q484.JointCrystal.ManyNodeSingleFrequency
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Readout Q484.Upper Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {I Γ : Type} [Group Γ] [LinearOrder I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  {N d : ℕ} [NeZero N]
  {Y A D : Type} [AddCommGroup Y] [AddCommGroup A] [AddCommGroup D]
  [DistribMulAction Γ Y] [DistribMulAction Γ A] [DistribMulAction Γ D]
  (h : Fin d ≃ Col I (PairIndex I))
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N) (β : killedBy N A ≃+ ZMod N × ZMod N)
  (π : I → Y →+ A)
  (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((b z).1 i)).val)
  (equiv : ∀ i (g : Γ) y, π i (g • y) = g • π i y)

open Q484.Smooth Q484.Arch
local notation "G" => Multiplicative (Fin d → ZMod N)

include proj equiv in
theorem manyNodeScalarAxisError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) 
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (u (h.symm .scalar)) 0 x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm .scalar)))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curveMarkedSource h i (idx y).1,(idx y).2)
        (curveMarkedSource h i (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm .scalar)) (manyNodeAxisFlow dir u (h.symm .scalar)) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  have e := manyNodeActualError h P Q hQ fixed b β₀ β π proj equiv i g κ τ ζ hζ χ hχ
    (u (h.symm .scalar)) 0 (manyNodeAxisFlow dir u (h.symm .scalar)) L hε hbad U V jet block decomp uJet
  dsimp only at e
  rw [manyNodeScalarFrequency,manyNodeAxisChar M.val M.isUnit κ τ ζ hζ χ hχ u (h.symm .scalar)] at e
  exact e

#print axioms manyNodeScalarAxisError

include proj equiv in
theorem manyNodeLogAxisError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t : Fin 2)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode none t (-(u (h.symm (.log i t))))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.log i t))))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curveMarkedSource h i (idx y).1,(idx y).2)
        (curveMarkedSource h i (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm (.log i t))) (manyNodeAxisFlow dir u (h.symm (.log i t))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  have e := manyNodeActualError h P Q hQ fixed b β₀ β π proj equiv i g κ τ ζ hζ χ hχ
    0 (manyNodeSingleMode none t (-(u (h.symm (.log i t))))) (manyNodeAxisFlow dir u (h.symm (.log i t))) L hε hbad U V jet block decomp uJet
  dsimp only at e
  rw [manyNodeLogFrequency,manyNodeAxisChar M.val M.isUnit κ τ ζ hζ χ hχ u (h.symm (.log i t))] at e
  exact e

#print axioms manyNodeLogAxisError

include proj equiv in
theorem manyNodeMovingAxisError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.moving t j))))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curveMarkedSource h i (idx y).1,(idx y).2)
        (curveMarkedSource h i (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm (.moving t j))) (manyNodeAxisFlow dir u (h.symm (.moving t j))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  have e := manyNodeActualError h P Q hQ fixed b β₀ β π proj equiv i g κ τ ζ hζ χ hχ
    0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) (manyNodeAxisFlow dir u (h.symm (.moving t j))) L hε hbad U V jet block decomp uJet
  dsimp only at e
  rw [manyNodeMovingFrequency,manyNodeAxisChar M.val M.isUnit κ τ ζ hζ χ hχ u (h.symm (.moving t j))] at e
  exact e

#print axioms manyNodeMovingAxisError

theorem manyNodeFixedAxisError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β₀) (manyNodeLabelInj β₀) (manyNodeLabelOnto β₀)
      (0 : D) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.fixed t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.fixed t j))))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curveMarkedSource (h.trans manyNodeSwap) i (idx y).1,(idx y).2)
        (curveMarkedSource (h.trans manyNodeSwap) i (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm (.fixed t j))) (manyNodeAxisFlow dir u (h.symm (.fixed t j))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  have e := manyNodeFixedError h P Q hQ fixed b β₀ β i g κ τ ζ hζ χ hχ
    (manyNodeSingleMode (some j) t (u (h.symm (.fixed t j)))) (fun _ => rfl) (manyNodeAxisFlow dir u (h.symm (.fixed t j))) L hε hbad U V jet block decomp uJet
  dsimp only at e
  rw [manyNodeFixedFrequency,manyNodeAxisChar M.val M.isUnit κ τ ζ hζ χ hχ u (h.symm (.fixed t j))] at e
  exact e

#print axioms manyNodeFixedAxisError

end
end Q484.JointCrystal
