import JMapHeightN17Grid
import JMapHeightN17Correct
import N17FullLabelLoss

namespace Q484.Height
open scoped Classical
noncomputable section

variable {N r : ℕ} [NeZero N]

abbrev n17GridBlocks (N r : ℕ) :=
  (Fin r → Fin 2 → ZMod N) × (Fin (r*(r+1)/2) → ZMod N) ×
    (Fin 2 → Fin 2 → ZMod N)

def n17FullToGrid (N r : ℕ) [NeZero N] :
    N17FullLabel N r ≃ Fin N × n17GridBlocks N r where
  toFun x := ((ZMod.finEquiv N).symm x.1,
    (fun i => (finTwoArrowEquiv _).symm (x.2.2 (Fin.castAdd 2 i))),
    x.2.1, fun i => (finTwoArrowEquiv _).symm (x.2.2 (Fin.natAdd r i)))
  invFun y := (ZMod.finEquiv N y.1, y.2.2.1,
    Fin.append (fun i => finTwoArrowEquiv _ (y.2.1 i))
      (fun i => finTwoArrowEquiv _ (y.2.2.2 i)))
  left_inv := by
    rintro ⟨a,b,c⟩
    simp only [RingEquiv.apply_symm_apply, Equiv.apply_symm_apply, Fin.append_castAdd_natAdd]
  right_inv := by
    rintro ⟨a,b,c,d⟩
    simp only [RingEquiv.symm_apply_apply, Fin.append_left, Fin.append_right,
      Equiv.symm_apply_apply]

theorem n17FullToGrid_spec (x : N17FullLabel N r) :
    let y := n17FullToGrid N r x
    y.1.val = x.1.val ∧ y.2.2.1 = x.2.1 ∧
    (∀ i, finTwoArrowEquiv _ (y.2.1 i) = x.2.2 (Fin.castAdd 2 i)) ∧
    (∀ i, finTwoArrowEquiv _ (y.2.2.2 i) = x.2.2 (Fin.natAdd r i)) := by
  intro y
  refine ⟨?_,rfl,fun i => Equiv.apply_symm_apply (finTwoArrowEquiv _) _,
    fun i => Equiv.apply_symm_apply (finTwoArrowEquiv _) _⟩
  change ((ZMod.finEquiv N).symm x.1).val = x.1.val
  cases N with
  | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
  | succ n => rfl

variable {G V J K : Type*} [AddCommGroup G] [NormedField K]

def n17FullGridMap (R Q : G) (h : N • Q = R)
    (basis : n17GridBlocks N r ≃ {T : G // N • T = 0}) :
    N17FullLabel N r ≃ n17Grid R N :=
  (n17FullToGrid N r).trans (n17GridLabels R Q h basis)

theorem n17GridFullLabelTransport (R Q : G) (Qv : V → G)
    (h : N • Q = R) (hv : ∀ v, N • Qv v = R)
    (basis : n17GridBlocks N r ≃ {T : G // N • T = 0})
    (C : Matrix (N17FullLabel N r) (N17FullLabel N r) K)
    (A : J → Matrix (N17FullLabel N r) (N17FullLabel N r) K) :
    let L := n17FullGridMap R Q h basis
    let Lv := fun v => n17FullGridMap R (Qv v) (hv v) basis
    let e := fun v => L.trans (Lv v).symm
    let τ := fun x => basis (n17FullToGrid N r x).2
    (∀ v x, Lv v (e v x) = L x ∧ (e v x).1 = x.1 ∧
      (τ (e v x)).val = (τ x).val + x.1.val • (Q - Qv v) ∧ N • (Q - Qv v) = 0) ∧
    (∀ v j, (n17ZeroRows (e v) j).card * N^2 = Fintype.card (N17FullLabel N r)) ∧
    (∀ v, (Finset.univ.biUnion (n17ZeroRows (e v))).card * N^2 ≤
      (r+2) * Fintype.card (N17FullLabel N r)) ∧
    ∃ Cv : V → Matrix (N17FullLabel N r) (N17FullLabel N r) K, ∀ v,
      (1 - Cv v).rank = (1 - C).rank ∧
      ∀ j, (A j * C).submatrix (e v) (e v) =
        (A j).submatrix (e v) (e v) * Cv v := by
  intro L Lv e τ
  refine ⟨?_,fun v j => n17ZeroRowsCard (e v) j,fun v => n17FullLabelLoss (e v),
    n17_common_correction e C A⟩
  intro v x
  have grid : Lv v (e v x) = L x := (Lv v).apply_symm_apply (L x)
  let a := fun y : N17FullLabel N r => (n17FullToGrid N r y).1
  have pair := (n17GridEquiv R (Qv v) (hv v)).symm_apply_eq.mpr
    (show L x = n17GridEquiv R (Qv v) (hv v) (a (e v x),τ (e v x)) from grid.symm)
  have H := n17GridChange R Q (Qv v) h (hv v) (a x) (τ x)
  change (n17GridEquiv R (Qv v) (hv v)).symm
    (n17GridEquiv R Q h (a x,τ x)) = (a (e v x),τ (e v x)) at pair
  let P := (n17GridEquiv R (Qv v) (hv v)).symm
    (n17GridEquiv R Q h (a x,τ x))
  change P.1 = a x ∧ P.2.val = (τ x).val + (a x).val • (Q - Qv v) ∧
    N • (Q - Qv v) = 0 at H
  change P = (a (e v x),τ (e v x)) at pair
  rw [pair] at H
  refine ⟨grid, (ZMod.finEquiv N).symm.injective H.1,?_,H.2.2⟩
  have ha : (a x).val = x.1.val := (n17FullToGrid_spec x).1
  rw [← ha]
  exact H.2.1

#print axioms n17FullToGrid_spec
#print axioms n17GridFullLabelTransport
end
end Q484.Height
