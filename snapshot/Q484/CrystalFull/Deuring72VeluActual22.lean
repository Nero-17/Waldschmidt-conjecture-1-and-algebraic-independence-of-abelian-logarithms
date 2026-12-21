import Q484.CrystalFull.Deuring72QuotientAction

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

theorem deuring72_velu_actual22 {L k : Type*} [Field L] [DecidableEq L]
    [IsAlgClosed L] [Infinite L] [Field k] [DecidableEq k]
    (C : ValuationSubring L) (t : C →+* k)
    (F V : WeierstrassCurve L) [F.IsElliptic] [V.IsElliptic]
    (Y : WeierstrassCurve k) [Y.IsElliptic]
    (u : F.toAffine.Point →+ Y.toAffine.Point) (r : V.toAffine.Point →+ Y.toAffine.Point)
    (ru : TracePointResidue (B := ↥C) C.toSubring.subtype t F Y u)
    (rv : TracePointResidue (B := ↥C) C.toSubring.subtype t V Y r)
    (sur : Function.Surjective u)
    (α : AddMonoid.End Y.toAffine.Point)
    (ns : ∀ n : ℤ, α ≠ (n : AddMonoid.End Y.toAffine.Point)) (m : ℤ)
    (q : F.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (away : ∀ x, α (u x) + m • u x ≠ 0 → r (q x) = α (u x) + m • u x)
    (w : VariableChange C) (ht : w.map t = 1)
    (he : w.map C.toSubring.subtype • V = F) :
    ∃ γ : AddMonoid.End F.toAffine.Point, TraceRationalMap γ ∧
      ∀ x, u (γ x) = α (u x) := by
  have nonzero : ∃ y, α (u y) + m • u y ≠ 0 := by
    by_contra! h
    apply ns (-m)
    ext z
    obtain ⟨y,rfl⟩ := sur z
    rw [AddMonoid.End.intCast_apply, neg_smul]
    exact eq_neg_of_add_eq_zero_left (h y)
  obtain ⟨y,hy⟩ := nonzero
  refine deuring72_quotient_action C t F V Y u r ru rv α m q rat ?_ w ht he
  intro x
  by_cases hx : α (u x) + m • u x = 0
  · have eq : α (u (x+y)) + m • u (x+y) = α (u y) + m • u y := by
      rw [map_add, map_add, smul_add, add_add_add_comm, hx, zero_add]
    have h := (away (x+y) (eq.trans_ne hy)).trans eq
    rw [map_add, map_add, away y hy] at h
    rw [hx]
    exact add_right_cancel (h.trans (zero_add _).symm)
  · exact away x hx

#print axioms deuring72_velu_actual22
end Q484.CrystalFull
