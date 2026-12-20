import Q484.JointCrystal.CurveStableData
import Q484.Height.WordReduction
namespace Q484.Katz
open Q484.JointCrystal Q484.Height Q484.Crystal Q484.Upper Q484.Stopping
variable {I G E D Y : Type} [LinearOrder I] [IsEmpty I] [Group G]
  [AddCommGroup E] [AddCommGroup D] [AddCommGroup Y]
  [DistribMulAction G E] [DistribMulAction G D] [DistribMulAction G Y]
  {N : ℕ} [NeZero N]
  (P Q : Y) (hQ : N • Q = P) (fixed : ∀ g : G, g • P = P)
  (b : killedBy N Y ≃+ TorsionCoords I N)
  (β₀ : killedBy N D ≃+ ZMod N × ZMod N)
  (β : killedBy N E ≃+ ZMod N × ZMod N)

theorem entry76_empty_column : columnLinear N P Q hQ fixed b = 1 := by
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  rw [columnLinear_apply,column_formula]
  exact Prod.ext rfl (Prod.ext (funext fun i => isEmptyElim i)
    (funext fun j => isEmptyElim j.val.1))

theorem entry76_empty_product :
    columnProduct (columnLinear N P Q hQ fixed b) (doublePure N β₀ β) =
      columnProduct (I:=I) (Γ:=G) 1 (doublePure N β₀ β) := by
  rw [entry76_empty_column]

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
theorem entry76_empty_marks (k : ℕ) (e : ℤ) {p : ℕ} [Fact p.Prime] (hd : p ∣ N)
    (ρ : G →* CoordinateAut (Col I (PairIndex I)) N)
    (u : I → ZMod p × ZMod p) (c : PairIndex I → ZMod p)
    (x : FrameWord I (PairIndex I) k → ZMod p) :
    reduceRepresentation hd (wordRepresentation k ρ) 1 x =
      modTensor p (markFieldMatrix (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
        (e : ZMod p) ((1 : ℤ) : ZMod p) u c) x := by
  have h : (reduceRepresentation hd ρ 1).toLinearMap =
      markFieldLinear (fun a : PairIndex I => a.val.1) (fun a => a.val.2)
        (e : ZMod p) ((1 : ℤ) : ZMod p) u c := by
    rw [map_one]
    apply LinearMap.ext
    intro z
    funext i
    cases i with
    | log i a => exact isEmptyElim i
    | center j => exact isEmptyElim j.val.1
    | _ => rfl
  rw [wordRepresentation_reduce,h]
  rfl

#print axioms entry76_empty_column
#print axioms entry76_empty_product
#print axioms entry76_empty_marks
end Q484.Katz
