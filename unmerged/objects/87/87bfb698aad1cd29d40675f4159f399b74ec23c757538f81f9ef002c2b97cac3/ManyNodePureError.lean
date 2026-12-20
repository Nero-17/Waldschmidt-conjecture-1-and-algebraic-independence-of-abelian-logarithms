import Q484.JointCrystal.ManyNodePurePerm
import Q484.JointCrystal.ManyNodePureRank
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

open Q484.Smooth Q484.Arch
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodePureScalarError {K : Type} [Field K]
    (g : Γ) (τ : K →+* ℂ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (0 : A) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (u (h.symm .scalar)) (0 : Option (Fin 2) → Fin 2 → ℤ) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm .scalar)))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curvePureSource h () (idx y).1,(idx y).2)
        (curvePureSource h () (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm .scalar)) (manyNodeAxisFlow dir u (h.symm .scalar)) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  obtain ⟨hr,H,E,he,hL,hE⟩ := manyNodePureRank h S idx U V jet block τ
    (fun x => c (perm x)) hε hbad decomp uJet
  have hp := manyNodePureMovingPerm h P Q hQ fixed b β₀ β g
  refine ⟨hr,H,E,he.trans (congrArg (fun T => T + H + E) ?_),hL,hE⟩
  apply manyNodeShiftLetter
  intro y
  funext k
  simp only [Function.comp_apply,c,stationJetCoeff,perm]
  rw [hp y.toAdd (u (h.symm .scalar)) (0 : Option (Fin 2) → Fin 2 → ℤ) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureScalarError

theorem manyNodePureMovingError {K : Type} [Field K]
    (g : Γ) (τ : K →+* ℂ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2)
    (L : ℕ) {bad q : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbad : bad*q ≤ Fintype.card (FullGrid (Fin 2) N)) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (0 : A) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.moving t j))))
    let S := jetIndices d L
    let idx := manyNodeJetOrder L (Multiplicative.toAdd : G ≃ _) Multiplicative.toAdd.bijective
    let Y := JetIndex d L × G
    ∀ (U : Matrix (FullGrid (Fin 2) N × ↥S) (FullGrid (Fin 2) N × ↥S) K) (V : Matrix Y Y K),
    (∃ t, V = shiftedJet S idx 1 t) →
    (∀ y x, (idx y).1 = (idx x).1 →
      V y x = U (curvePureSource h () (idx y).1,(idx y).2)
        (curvePureSource h () (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm (.moving t j))) (manyNodeAxisFlow dir u (h.symm (.moving t j))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  obtain ⟨hr,H,E,he,hL,hE⟩ := manyNodePureRank h S idx U V jet block τ
    (fun x => c (perm x)) hε hbad decomp uJet
  have hp := manyNodePureMovingPerm h P Q hQ fixed b β₀ β g
  refine ⟨hr,H,E,he.trans (congrArg (fun T => T + H + E) ?_),hL,hE⟩
  apply manyNodeShiftLetter
  intro y
  funext k
  simp only [Function.comp_apply,c,stationJetCoeff,perm]
  rw [hp y.toAdd 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureMovingError

theorem manyNodePureFixedError {K : Type} [Field K]
    (g : Γ) (τ : K →+* ℂ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2)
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
      V y x = U (curvePureSource (h.trans manyNodeSwap) () (idx y).1,(idx y).2)
        (curvePureSource (h.trans manyNodeSwap) () (idx y).1,(idx x).2)) →
    (∃ H E, U.map τ = shiftedJet S (Equiv.refl _) 1 (fun x => c (perm x)) + H + E ∧
      H.rank ≤ bad*S.card ∧ ∀ y x, ‖E y x‖ ≤ ε) →
    (∃ t, U = shiftedJet S (Equiv.refl _) 1 t) →
    let rows := Fintype.card (Fin d → ZMod N) / Fintype.card (FullGrid (Fin 2) N) * bad
    rows * q ≤ Fintype.card (Fin d → ZMod N) ∧
    ∃ H E, V.map τ = globalShiftLetter L (manyNodeAxisPhase M.val M.isUnit u (h.symm (.fixed t j))) (manyNodeAxisFlow dir u (h.symm (.fixed t j))) + H + E ∧
      H.rank ≤ rows * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε := by
  intro ρ M perm c S idx Y U V jet block decomp uJet rows
  obtain ⟨hr,H,E,he,hL,hE⟩ := manyNodePureRank (h.trans manyNodeSwap) S idx U V jet block τ
    (fun x => c (perm x)) hε hbad decomp uJet
  have hp := manyNodePureFixedPerm h P Q hQ fixed b β₀ β g
  refine ⟨hr,H,E,he.trans (congrArg (fun T => T + H + E) ?_),hL,hE⟩
  apply manyNodeShiftLetter
  intro y
  funext k
  simp only [Function.comp_apply,c,stationJetCoeff,perm]
  rw [hp y.toAdd 0 (manyNodeSingleMode (some j) t (u (h.symm (.fixed t j)))) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureFixedError

end
end Q484.JointCrystal

