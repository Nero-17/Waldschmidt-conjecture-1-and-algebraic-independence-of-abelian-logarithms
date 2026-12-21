import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Height

private theorem threeShiftRecover {A : Type*} [AddCommGroup A] {n N : ℕ}
    (cop : n.Coprime N) (x : A) (hx : N • x = 0) :
    n.gcdA N • (n • x) = x := by
  have h := congrArg (fun z : ℤ => z • x) (Nat.gcd_eq_gcd_ab n N)
  simp only [cop.gcd_eq_one,Nat.cast_one,one_smul,add_smul,mul_smul,natCast_zsmul] at h
  rw [smul_comm N (n.gcdB N),hx,smul_zero,add_zero,smul_comm n] at h
  exact h.symm

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] {N m : ℕ}
    (q : E →+ F) (q' : F →+ E)
    (left : ∀ x, q' (q x) = m^2 • x) (right : ∀ y, q (q' y) = m^2 • y)
    (cop : N.Coprime m)

/-- The inverse on torsion is the dual map scaled by the Bézout coefficient of m². -/
def threeShiftIsogeny : killedBy N E ≃+ killedBy N F where
  toFun := torsionProjection N q
  invFun y := ⟨(m^2).gcdA N • q' y.val, by
    change N • ((m^2).gcdA N • q' y.val) = 0
    rw [smul_comm N ((m^2).gcdA N), ← map_nsmul, show N • y.val = 0 from y.property,
      map_zero,smul_zero]⟩
  left_inv x := by
    apply Subtype.ext
    change (m^2).gcdA N • q' (q x.val) = x.val
    rw [left]
    exact threeShiftRecover (cop.symm.pow_left 2) x.val x.property
  right_inv y := by
    apply Subtype.ext
    change q ((m^2).gcdA N • q' y.val) = y.val
    rw [map_zsmul,right]
    exact threeShiftRecover (cop.symm.pow_left 2) y.val y.property
  map_add' := map_add (torsionProjection N q)

theorem threeShiftIsogeny_apply (x : killedBy N E) :
    (threeShiftIsogeny q q' left right cop x).val = q x.val := rfl

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ F]
    (comm : ∀ (g : Γ) x, q (g • x) = g • q x)

include comm in
theorem threeShiftIsogeny_equivariant (g : Γ) (x : killedBy N E) :
    threeShiftIsogeny q q' left right cop (torsionTranslate N g x) =
      torsionTranslate N g (threeShiftIsogeny q q' left right cop x) :=
  Subtype.ext (comm g x.val)

include comm in
theorem threeShiftIsogeny_symm_equivariant (g : Γ) (y : killedBy N F) :
    (threeShiftIsogeny q q' left right cop).symm (torsionTranslate N g y) =
      torsionTranslate N g ((threeShiftIsogeny q q' left right cop).symm y) := by
  apply (threeShiftIsogeny q q' left right cop).injective
  rw [AddEquiv.apply_symm_apply,threeShiftIsogeny_equivariant q q' left right cop comm,
    AddEquiv.apply_symm_apply]

#print axioms threeShiftIsogeny
#print axioms threeShiftIsogeny_equivariant
#print axioms threeShiftIsogeny_symm_equivariant
end Q484.MixedSlots
