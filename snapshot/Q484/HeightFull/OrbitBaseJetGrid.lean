import Q484.HeightFull.OrbitBaseJet
import Q484.HeightFull.OrbitGridCoordinates
import Q484.Height.PureRepresentation
import Q484.Crystal.ColumnCount

namespace Q484.Height
open Q484.Crystal
noncomputable section
set_option maxHeartbeats 2200000
variable {I E B Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ B] {N : ℕ} [NeZero N]
    (P Q : E) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)

def orbitMarkedPoint (x : Col I (PairIndex I) → ZMod N) : E :=
  let m := (columnSplit I N x).1
  m.1.val • Q + (basis.symm m.2).val

def orbitPurePoint (x : Col I (PairIndex I) → ZMod N) (side : Bool) (j : Fin 2) : B :=
  let Y := (columnSplit I N x).2
  let X := if side then Y.2 else Y.1
  (β.symm (X 0 j,X 1 j)).val

include hQ in
theorem orbitMarkedPoint_scale (n : ℤ) (x : Col I (PairIndex I) → ZMod N) :
    N • orbitMarkedPoint (n • Q) basis x = (x .scalar).val • (n • P) := by
  let z := basis.symm (columnSplit I N x).1.2
  change N • ((x .scalar).val • (n • Q) + z.val) = (x .scalar).val • (n • P)
  rw [smul_add,show N • z.val = 0 from z.property,add_zero,
    smul_comm N (x .scalar).val,smul_comm N n,hQ]

theorem orbitMarkedPoint_eq (g : Γ) (x : Col I (PairIndex I) → ZMod N) :
    let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g
    g • orbitMarkedPoint Q basis x = orbitMarkedPoint Q basis (A x) := by
  intro A
  let m := (columnSplit I N x).1
  have he := orbit_column_point N P Q hQ fixed basis (AddMonoidHom.id E) Q basis rfl
    (fun _ => rfl) g m
  unfold orbitMarkedPoint
  dsimp only
  rw [show (columnSplit I N (A x)).1 = columnLinear N P Q hQ fixed basis g m from
    columnProduct_fst _ _ _ _]
  have hs : (columnLinear N P Q hQ fixed basis g m).1 = m.1 := by
    rw [columnLinear_apply,column_formula]
  rw [hs]
  exact he

theorem orbitPurePoint_eq (g : Γ) (x : Col I (PairIndex I) → ZMod N) (side : Bool) (j : Fin 2) :
    let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g
    g • orbitPurePoint β x side j = orbitPurePoint β (A x) side j := by
  intro A
  have h (Y : Matrix (Fin 2) (Fin 2) (ZMod N)) :
      g • (β.symm (Y 0 j,Y 1 j)).val =
        (β.symm (pureBlock N β g Y 0 j,pureBlock N β g Y 1 j)).val := by
    have hpair : (pureBlock N β g Y 0 j,pureBlock N β g Y 1 j) =
        β (torsionTranslate N g (β.symm (Y 0 j,Y 1 j))) := by
      simp [pureBlock,pureColumn]
    rw [hpair,β.symm_apply_apply]
    rfl
  unfold orbitPurePoint
  dsimp only
  rw [show columnSplit I N (A x) = _ from columnProduct_split
    (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g x]
  cases side
  · exact h (columnSplit I N x).2.1
  · exact h (columnSplit I N x).2.2

theorem orbitGridPoints_eq {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I)) (g : Γ) (x : Multiplicative (Fin d → ZMod N)) :
    let A := columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g
    let y := orbitGridPerm idx A x
    g • orbitMarkedPoint Q basis (x.toAdd ∘ idx.symm) =
      orbitMarkedPoint Q basis (y.toAdd ∘ idx.symm) ∧
    ∀ side j, g • orbitPurePoint β (x.toAdd ∘ idx.symm) side j =
      orbitPurePoint β (y.toAdd ∘ idx.symm) side j := by
  intro A y
  have he : y.toAdd ∘ idx.symm = A (x.toAdd ∘ idx.symm) := by
    change (A (x.toAdd ∘ idx.symm) ∘ idx) ∘ idx.symm = _
    rw [Function.comp_assoc,idx.self_comp_symm,Function.comp_id]
  rw [he]
  exact ⟨orbitMarkedPoint_eq P Q hQ fixed basis β g _,orbitPurePoint_eq P Q hQ fixed basis β g _⟩

end
#print axioms orbitMarkedPoint_scale
#print axioms orbitGridPoints_eq
end Q484.Height
