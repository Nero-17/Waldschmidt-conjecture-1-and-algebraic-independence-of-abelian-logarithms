import Q484.Crystal.TraceSlopeCoordinate
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine Polynomial

theorem jetModelCountPairs {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)
    (n m : ℕ) (hm : 0 < m) (f : k[X])
    (card : Nat.card {P : D.toAffine.Point // n • P = 0} = n^2)
    (small : Nat.card {P : D.toAffine.Point // m • P = 0} = m^2)
    (roots : ∀ P : D.toAffine.Point, n • P = 0 → m • P ≠ 0 →
      (2:ℕ) • P ≠ 0 ∧ affineCoords D.toAffine P false ∈ f.roots) :
    n^2 ≤ m^2 + f.roots.toFinset.card * 2 := by
  classical
  let T := D.toAffine.Point
  letI := WellOrderingRel.isWellOrder (α := T)
  letI : LinearOrder T := linearOrderOfSTO WellOrderingRel
  letI : Finite {P : T // m • P = 0} := Nat.finite_of_card_ne_zero
    (small.trans_ne (pow_ne_zero _ hm.ne'))
  let s : {P : T // n • P = 0} → {P : T // m • P = 0} ⊕ (↥f.roots.toFinset × Bool) :=
    fun p => if h : m • p.val = 0 then .inl ⟨p.val,h⟩ else
      .inr (⟨_,Multiset.mem_toFinset.mpr (roots _ p.property h).2⟩,decide (p.val < -p.val))
  have inj : Function.Injective s := by
    intro p q eq
    unfold s at eq
    split at eq <;> split at eq
    · have ht := congrArg Subtype.val (Sum.inl.inj eq); exact Subtype.ext ht
    · contradiction
    · contradiction
    · rename_i hp hq
      obtain ⟨ex,sgn⟩ := Prod.mk.inj (Sum.inr.inj eq)
      have np : p.val ≠ 0 := fun h => hp (by rw [h,smul_zero])
      have nq : q.val ≠ 0 := fun h => hq (by rw [h,smul_zero])
      rcases (trace_slope_coordinate_iff D.toAffine p.val q.val np nq).mp
        (congrArg Subtype.val ex) with e|e
      · exact Subtype.ext e.symm
      have neq : p.val ≠ -p.val := by
        intro h
        apply (roots _ p.property hp).1
        rw [two_nsmul,← eq_neg_iff_add_eq_zero]
        exact h
      rw [e,neg_neg] at sgn
      rcases lt_or_gt_of_ne neq with h|h
      · simp [h,not_lt.mpr h.le] at sgn
      · simp [h,not_lt.mpr h.le] at sgn
  haveI : Finite {P : T // n • P = 0} := Finite.of_injective _ inj
  have le := Nat.card_le_card_of_injective s inj
  rw [Nat.card_sum,Nat.card_prod,small,card] at le
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_bool] using le
end Q484.CrystalFull
