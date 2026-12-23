import Mathlib

namespace Q484.Curve
open Module Submodule

theorem n49_fiber_dimension {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Submodule K V) (s r a : ℕ)
    (hs : finrank K S = s) (ha : finrank K V = a) (hr : r ≤ a) :
    (r < s → IsEmpty {W : Submodule K V // S ≤ W ∧ finrank K W = r}) ∧
    (s ≤ r → (∃ e : {W : Submodule K V // S ≤ W ∧ finrank K W = r} ≃
        {U : Submodule K (V ⧸ S) // finrank K U = r - s},
      (∀ W, (e W).val = W.val.map S.mkQ) ∧
      (∀ U, (e.symm U).val = U.val.comap S.mkQ)) ∧
      finrank K (V ⧸ S) = a - s ∧ (a - s) - (r - s) = a - r ∧
      r * (a - r) - (r - s) * (a - r) = s * (a - r)) := by
  have dim (W : Submodule K V) (h : S ≤ W) :
      finrank K (W.map S.mkQ) + s = finrank K W := by
    have kerEq : LinearMap.ker (S.mkQ.domRestrict W) = S.comap W.subtype := by
      ext x
      change S.mkQ (x : V) = 0 ↔ (x : V) ∈ S
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    have d := (S.mkQ.domRestrict W).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, kerEq,
      (Submodule.comapSubtypeEquivOfLe h).finrank_eq, hs] at d
    exact d
  have inverse (U : Submodule K (V ⧸ S)) : (U.comap S.mkQ).map S.mkQ = U :=
    Submodule.map_comap_eq_self (by simp)
  constructor
  · intro h
    constructor
    rintro ⟨W,hW,dW⟩
    have := dim W hW
    omega
  intro h
  have dq := S.finrank_quotient_add_finrank
  refine ⟨?_, by omega, by omega, ?_⟩
  · let e : {W : Submodule K V // S ≤ W ∧ finrank K W = r} ≃
        {U : Submodule K (V ⧸ S) // finrank K U = r - s} :=
      { toFun := fun W => ⟨W.val.map S.mkQ, by
          have d := dim W.val W.property.1
          rw [W.property.2] at d
          omega⟩
        invFun := fun U => ⟨U.val.comap S.mkQ, S.le_comap_mkQ U.val, by
          have d := dim _ (S.le_comap_mkQ U.val)
          rw [inverse, U.property] at d
          omega⟩
        left_inv := fun W => Subtype.ext (by
          change (W.val.map S.mkQ).comap S.mkQ = W.val
          rw [Submodule.comap_map_mkQ, sup_eq_right.mpr W.property.1])
        right_inv := fun U => Subtype.ext (inverse U.val) }
    exact ⟨e, fun _ => rfl, fun _ => rfl⟩
  · rw [← Nat.sub_mul, Nat.sub_sub_self h]

#print axioms n49_fiber_dimension
end Q484.Curve
