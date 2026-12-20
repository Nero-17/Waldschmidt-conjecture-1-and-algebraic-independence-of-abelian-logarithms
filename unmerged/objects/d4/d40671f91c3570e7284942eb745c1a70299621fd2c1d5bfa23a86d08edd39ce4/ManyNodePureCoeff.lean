import Q484.JointCrystal.ManyNodePairedSource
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

theorem manyNodePureScalarCoeff
    (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (0 : A) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue (u (h.symm .scalar)) (0 : Option (Fin 2) → Fin 2 → ℤ) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm .scalar)))
    ∀ y : G, c (perm (curvePureSource h () y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm .scalar)) (fun _ => manyNodeAxisFlow dir u (h.symm .scalar)) y := by
  intro ρ M perm c y
  have hp := manyNodePureMovingPerm h P Q hQ fixed b β₀ β g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd (u (h.symm .scalar)) (0 : Option (Fin 2) → Fin 2 → ℤ) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureScalarCoeff

theorem manyNodePureMovingCoeff
    (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (0 : A) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.moving t j))))
    ∀ y : G, c (perm (curvePureSource h () y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm (.moving t j))) (fun _ => manyNodeAxisFlow dir u (h.symm (.moving t j))) y := by
  intro ρ M perm c y
  have hp := manyNodePureMovingPerm h P Q hQ fixed b β₀ β g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd 0 (manyNodeSingleMode (some j) t (u (h.symm (.moving t j)))) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureMovingCoeff

theorem manyNodePureFixedCoeff
    (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ) (t j : Fin 2) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β₀) (manyNodeLabelInj β₀) (manyNodeLabelOnto β₀)
      (0 : D) (fun s : Γ => by simp) g
    let c := stationJetCoeff (fun x : FullGrid (Fin 2) N =>
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue 0 (manyNodeSingleMode (some j) t (u (h.symm (.fixed t j)))) x).val / N))
      (fun _ => (manyNodeAxisFlow dir u (h.symm (.fixed t j))))
    ∀ y : G, c (perm (curvePureSource (h.trans manyNodeSwap) () y.toAdd)) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit u (h.symm (.fixed t j))) (fun _ => manyNodeAxisFlow dir u (h.symm (.fixed t j))) y := by
  intro ρ M perm c y
  have hp := manyNodePureFixedPerm h P Q hQ fixed b β₀ β g
  funext k
  simp only [c,stationJetCoeff,perm]
  rw [hp y.toAdd 0 (manyNodeSingleMode (some j) t (u (h.symm (.fixed t j)))) (fun _ => rfl)]
  simp [manyNodeAxisPhase,gridCharacterResidue,curvePureSource,curveBoxPair,curveBoxColumn,
    manyNodeSingleMode,ite_mul,ZMod.stdAddChar_apply,ZMod.toCircle_apply,
    ZMod.natCast_zmod_val,manyNodeSwap]
  exact Or.inl rfl

#print axioms manyNodePureFixedCoeff

end
end Q484.JointCrystal
