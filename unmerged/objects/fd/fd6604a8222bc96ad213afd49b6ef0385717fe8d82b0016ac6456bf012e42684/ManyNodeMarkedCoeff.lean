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

  (π : I → Y →+ A)
  (proj : ∀ (z : killedBy N Y) (i : I), π i z.val = (β.symm ((b z).1 i)).val)
  (equiv : ∀ i (g : Γ) y, π i (g • y) = g • π i y)

open Q484.Smooth Q484.Arch
local notation "G" => Multiplicative (Fin d → ZMod N)

include proj equiv in
theorem manyNodeMarkedScalarCoeff
    (i : I) (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (u (h.symm .scalar)) (0 : Option (Fin 2) → Fin 2 → ℤ) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm .scalar)))
    ∀ y : G, c (perm (curveMarkedSource h i y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm .scalar)) (fun _ => manyNodeAxisFlow dir u (h.symm .scalar)) y := by
  intro ρ M perm c y
  have hp := manyNodeActualPerm h P Q hQ fixed b β₀ β π proj equiv
    (manyNodeLabel β) (fun _ => rfl) (manyNodeLabelInj β) (manyNodeLabelOnto β) i g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd]
  simp [manyNodeAxisPhase,gridCharacterResidue,curveMarkedSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val]
  exact Or.inl rfl

#print axioms manyNodeMarkedScalarCoeff

include proj equiv in
theorem manyNodeMarkedMovingCoeff
    (i : I) (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.moving t j))))
    ∀ y : G, c (perm (curveMarkedSource h i y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm (.moving t j))) (fun _ => manyNodeAxisFlow dir u (h.symm (.moving t j))) y := by
  intro ρ M perm c y
  have hp := manyNodeActualPerm h P Q hQ fixed b β₀ β π proj equiv
    (manyNodeLabel β) (fun _ => rfl) (manyNodeLabelInj β) (manyNodeLabelOnto β) i g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd]
  simp [manyNodeAxisPhase,gridCharacterResidue,curveMarkedSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val]
  exact Or.inl rfl

#print axioms manyNodeMarkedMovingCoeff

include proj equiv in
theorem manyNodeMarkedLogCoeff
    (i : I) (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t : Fin 2) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (π i Q) (fun s => manyNodePointFixed P Q hQ fixed π i s (equiv i s)) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode none t (-u (h.symm (.log i t)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.log i t))))
    ∀ y : G, c (perm (curveMarkedSource h i y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm (.log i t))) (fun _ => manyNodeAxisFlow dir u (h.symm (.log i t))) y := by
  intro ρ M perm c y
  have hp := manyNodeActualPerm h P Q hQ fixed b β₀ β π proj equiv
    (manyNodeLabel β) (fun _ => rfl) (manyNodeLabelInj β) (manyNodeLabelOnto β) i g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd]
  simp [manyNodeAxisPhase,gridCharacterResidue,curveMarkedSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val]
  exact Or.inl rfl

#print axioms manyNodeMarkedLogCoeff

end
end Q484.JointCrystal
