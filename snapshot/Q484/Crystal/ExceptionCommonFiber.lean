import Mathlib

namespace Q484.Crystal

/-- A separable isogeny out of a supersingular geometric fibre has
prime-to-p degree. Its degree is the number of geometric kernel points. -/
theorem exception_separable_degree {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (p : ℕ) [Fact p.Prime] (φ : P →+ Q) [Finite φ.ker]
    (ss : ∀ x : P, p • x = 0 → x = 0)
    (d : ℕ) (degree : d = Nat.card φ.ker) : Nat.Coprime p d := by
  rw [degree, (Fact.out : p.Prime).coprime_iff_not_dvd]
  intro hd
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hd
  have h : p • a = 0 := by
    rw [← ha]
    exact addOrderOf_nsmul_eq_zero a
  have e := congrArg φ.ker.subtype h
  rw [map_nsmul, map_zero] at e
  have az : a = 0 := Subtype.ext (ss _ e)
  rw [az, addOrderOf_zero] at ha
  exact (Fact.out : p.Prime).ne_one ha.symm

/-- Untwisting on geometric points transports the kernel bijectively.
The target may be identified with its twist by any additive equivalence. -/
theorem exception_untwisted_kernel {P Q R S : Type*}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    (source : P ≃+ R) (target : S ≃+ Q) (sep : R →+ S) :
    Nat.card ((target.toAddMonoidHom.comp sep).comp source.toAddMonoidHom).ker =
      Nat.card sep.ker := by
  let φ := (target.toAddMonoidHom.comp sep).comp source.toAddMonoidHom
  have iffker (x : P) : x ∈ φ.ker ↔ source x ∈ sep.ker := by
    change target (sep (source x)) = 0 ↔ sep (source x) = 0
    rw [map_eq_zero_iff _ target.injective]
  exact Nat.card_congr (show φ.ker ≃ sep.ker from
    { toFun := fun x => ⟨source x, (iffker x).mp x.property⟩
      invFun := fun y => ⟨source.symm y, (iffker _).mpr (by
        rw [source.apply_symm_apply]
        exact y.property)⟩
      left_inv := fun x => Subtype.ext (source.symm_apply_apply x)
      right_inv := fun y => Subtype.ext (source.apply_symm_apply y) })

#print axioms exception_separable_degree
#print axioms exception_untwisted_kernel

end Q484.Crystal
