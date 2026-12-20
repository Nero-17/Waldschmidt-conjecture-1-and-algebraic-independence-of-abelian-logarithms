import Q484.CrystalFull.Deuring72EndDescent
import Q484.CrystalFull.Deuring72EndScalar
import Q484.CrystalFull.Deuring72CMConjugate
import Q484.Crystal.WeierstrassJ

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve
universe u

set_option maxHeartbeats 2400000 in
theorem deuring72_cm_over_j {K L : Type u} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [IsAlgClosed K] [IsAlgClosed L] [CharZero K] [CharZero L]
    (count : TraceTorsionCount.{u} 0) (F : WeierstrassCurve L) [F.IsElliptic]
    (γ : AddMonoid.End F.toAffine.Point) (rg : TraceRationalMap γ)
    (ns : ∀ m : ℤ, γ ≠ (m : AddMonoid.End F.toAffine.Point))
    (j : K) (hj : algebraMap K L j = F.j) :
    ∃ β : AddMonoid.End (WeierstrassCurve.ofJ j).toAffine.Point, TraceRationalMap β ∧
      ∀ m : ℤ, β ≠ (m : AddMonoid.End (WeierstrassCurve.ofJ j).toAffine.Point) := by
  let E := WeierstrassCurve.ofJ j
  have eq : (E.map (algebraMap K L)).j = F.j := by
    rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j, hj]
  obtain ⟨v,hv⟩ := exists_variableChange_of_j_eq (E.map (algebraMap K L)) F eq
  obtain ⟨e,_,_,_,conj⟩ := deuring72_conjugate_rational _ v F hv
  obtain ⟨b,hb,comm,_⟩ := conj γ rg
  obtain ⟨β,hβ,act⟩ := deuring72_end_descent count E b hb
  refine ⟨β,hβ,?_⟩
  intro m hm
  have scalar := deuring72_end_scalar E L b hb m (by
    intro x
    rw [← act, hm, AddMonoid.End.intCast_apply, map_zsmul])
  apply ns m
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← comm, scalar, AddMonoid.End.intCast_apply, map_zsmul, AddMonoid.End.intCast_apply]

#print axioms deuring72_cm_over_j
end Q484.CrystalFull
