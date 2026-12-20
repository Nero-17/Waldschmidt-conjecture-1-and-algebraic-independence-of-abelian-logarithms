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


def manyNodeSwap : Col I (PairIndex I) ≃ Col I (PairIndex I) :=
  let f : Col I (PairIndex I) → Col I (PairIndex I)
    | .moving a b => .fixed a b
    | .fixed a b => .moving a b
    | c => c
  have inv : Function.Involutive f := by intro x; cases x <;> rfl
  ⟨f,f,inv,inv⟩

theorem manyNodeFixedPerm (i : I) (g : Γ) (x : Fin d → ZMod N)
    (m : Option (Fin 2) → Fin 2 → ℤ) (hm : ∀ t, m none t = 0) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let h' := h.trans manyNodeSwap
    gridCharacterResidue 0 m (fullGridPerm (manyNodeLabel β₀) (manyNodeLabelInj β₀)
      (manyNodeLabelOnto β₀) (0 : D) (fun s : Γ => by simp) g (curveMarkedSource h' i x)) =
    gridCharacterResidue 0 m (curveMarkedSource h' i (curveBoxTransport M.val M.isUnit x)) := by
  intro ρ M hh'
  let y := curveBoxTransport M.val M.isUnit x
  have hy : y ∘ h.symm = ρ g (x ∘ h.symm) := by
    have hh := curveBoxTransport_col h ρ g (x ∘ h.symm)
    rw [show (x ∘ h.symm) ∘ h = x from funext fun j => congrArg x (h.symm_apply_apply j)] at hh
    funext j
    exact (congrFun hh (h.symm j)).trans (congrArg (ρ g (x ∘ h.symm)) (h.apply_symm_apply j))
  let decode := curveModelDecode N P Q hQ b β₀ β
  have hd : decode (y ∘ h.symm) = curveModelTranslate N P fixed g (decode (x ∘ h.symm)) := by
    rw [hy]
    exact curveModelDecode_act N P Q hQ fixed b β₀ β g _
  have hp (j : Fin 2) : curveBoxPair hh' (.inr (.inl j)) y =
      torsionAction (manyNodeLabel β₀) (manyNodeLabelInj β₀) (manyNodeLabelOnto β₀) g
        (curveBoxPair hh' (.inr (.inl j)) x) := by
    apply manyNodeLabelInj β₀
    rw [label_torsionAction]
    exact congrArg (fun z => (z.2.1 j).val) hd
  simp only [gridCharacterResidue,hm,Int.cast_zero,zero_mul,fullGridPerm_apply,
    gridPerm_apply,curveMarkedSource]
  unfold y at hp
  simp only [hp]

#print axioms manyNodeFixedPerm
end
end Q484.JointCrystal


