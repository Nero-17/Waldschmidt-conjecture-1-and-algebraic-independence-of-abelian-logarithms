import Q484.JointCrystal.ManyNodeLabel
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
theorem manyNodeActualError {K : Type} [Field K]
    (i : I) (g : Γ) (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (a : ℤ) (m : Option (Fin 2) → Fin 2 → ℤ) (w : Fin d → ℂ)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N))
      (fun _ => w)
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
    ∃ H E, V.map τ = globalShiftLetter L (fun y => τ (globalShiftChar χ
      (curveBoxDual M.val M.isUnit κ) (curveBoxDual_bijective M.val M.isUnit κ)
      (fun j => (manyNodeFrequency h i a m j : ZMod N)) y : K)) w + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  obtain ⟨hr,H,E,he,hL,hE⟩ := manyNodeMarkedRank h i S idx U V jet block τ
    (fun x => c (perm x)) hε hbad decomp uJet
  have hp := manyNodeActualPerm h P Q hQ fixed b β₀ β π proj equiv
    (manyNodeLabel β) (fun _ => rfl) (manyNodeLabelInj β) (manyNodeLabelOnto β) i g
  have hs := manyNodeStation h i (manyNodeLabel β) (manyNodeLabelInj β)
    (manyNodeLabelOnto β) (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s))
    g M.val M.isUnit κ τ ζ hζ χ hχ a m w hp L
  exact ⟨hr,H,E,he.trans (congrArg (fun T => T + H + E) hs),hL,hE⟩

#print axioms manyNodeActualError
end
end Q484.JointCrystal
