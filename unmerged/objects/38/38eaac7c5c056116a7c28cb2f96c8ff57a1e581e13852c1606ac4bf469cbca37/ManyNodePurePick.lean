import Q484.JointCrystal.ManyNodePureCoeff
import Q484.JointCrystal.ManyNodePairedSource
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


variable [IsEmpty I] {S T : Type}
    (scalar : ℤ → S) (moving : Fin 2 → Fin 2 → ℤ → S) (fixedCol : Fin 2 → Fin 2 → ℤ → T)

def manyNodePurePick (l : Fin d) (v : ℤ) : S ⊕ T :=
  match h l with
  | .scalar => .inl (scalar v)
  | .log i _ => isEmptyElim i
  | .center j => isEmptyElim j.val.1
  | .moving t j => .inl (moving t j v)
  | .fixed t j => .inr (fixedCol t j v)

theorem manyNodePurePickCoeff (g : Γ) (dir : Matrix (Fin d) (Fin d) ℂ)
    (w : S → FullGrid (Fin 2) N → (Fin d → ℕ) → ℂ)
    (w' : T → FullGrid (Fin 2) N → (Fin d → ℕ) → ℂ) (m : ℕ) :
    let ρ := columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β)
    let M := curveBoxMatrix h ρ g
    let perm := fullGridPerm (manyNodeLabel β) (manyNodeLabelInj β) (manyNodeLabelOnto β)
      (0 : A) (fun s : Γ => by simp) g
    let perm' := fullGridPerm (manyNodeLabel β₀) (manyNodeLabelInj β₀) (manyNodeLabelOnto β₀)
      (0 : D) (fun s : Γ => by simp) g
    let raw := fun (a : ℤ) (freq : Option (Fin 2) → Fin 2 → ℤ) (l : Fin d) (v : ℤ) =>
      stationJetCoeff (fun x : FullGrid (Fin 2) N =>
        Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a freq x).val / N))
        (fun _ => manyNodeAxisFlow dir (fun _ => v) l)
    (∀ v, Int.natAbs v ≤ m → ∀ x, w (scalar v) x = raw v 0 (h.symm .scalar) v (perm x)) →
    (∀ t j v, Int.natAbs v ≤ m → ∀ x, w (moving t j v) x =
      raw 0 (manyNodeSingleMode (some j) t v) (h.symm (.moving t j)) v (perm x)) →
    (∀ t j v, Int.natAbs v ≤ m → ∀ x, w' (fixedCol t j v) x =
      raw 0 (manyNodeSingleMode (some j) t v) (h.symm (.fixed t j)) v (perm' x)) →
    ∀ l v, Int.natAbs v ≤ m → ∀ y : G,
      let i := manyNodePurePick h scalar moving fixedCol l v
      Sum.elim w w' i (Sum.elim (fun _ : S => manyNodeGridSource h none)
        (fun _ : T => curvePureSource (h.trans manyNodeSwap) ()) i y.toAdd) =
      stationJetCoeff (manyNodeAxisPhase M.val M.isUnit (fun _ => v) l)
        (fun _ => manyNodeAxisFlow dir (fun _ => v) l) y := by
  intro ρ M perm perm' raw hs hm hf l v hv y
  obtain ⟨col,rfl⟩ := h.symm.surjective l
  cases col with
  | log i _ => exact isEmptyElim i
  | center j => exact isEmptyElim j.val.1
  | scalar =>
    simp only [manyNodePurePick,h.apply_symm_apply,Sum.elim_inl,hs v hv]
    exact manyNodePureScalarCoeff h P Q hQ fixed b β₀ β g dir (fun _ => v) y
  | moving t j =>
    simp only [manyNodePurePick,h.apply_symm_apply,Sum.elim_inl,hm t j v hv]
    exact manyNodePureMovingCoeff h P Q hQ fixed b β₀ β g dir (fun _ => v) t j y
  | fixed t j =>
    simp only [manyNodePurePick,h.apply_symm_apply,Sum.elim_inr,hf t j v hv]
    exact manyNodePureFixedCoeff h P Q hQ fixed b β₀ β g dir (fun _ => v) t j y

#print axioms manyNodePurePickCoeff
end
end Q484.JointCrystal
