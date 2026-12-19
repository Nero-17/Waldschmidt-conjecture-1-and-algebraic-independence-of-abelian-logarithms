import Q484.Signed.PoitouLength

namespace Q484.Signed

/-- §8.1, lines 3602–3622. The global integral class and the characteristic
generators of its quotient and of the strict dual are fixed before choosing
the sign. The local exact sequences have the form supplied by selmer_actual_pt. -/
theorem signed_pt_common_global_class {R A J Y : Type*} {X : Fin 2 → Type*}
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [NormalizationMonoid R] [DecidableEq R]
    [AddCommGroup A] [Module R A] [Module.IsTorsionFree R A]
    [AddCommGroup J] [Module R J] [AddCommGroup Y] [Module R Y]
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    (rank : Module.rank R A = 1) (z : A) (restriction : A →ₗ[R] J)
    (col : Fin 2 → J →ₗ[R] R) (surj : ∀ i, Function.Surjective (col i))
    (k : ∀ i, X i →ₗ[R] Y)
    (pt : ∀ i, ∃ j : (J ⧸ LinearMap.ker (col i)) →ₗ[R] X i,
      Function.Exact ((LinearMap.ker (col i)).mkQ.comp restriction) j ∧
      Function.Exact j (k i) ∧ Function.Surjective (k i))
    (nz : ∀ i, col i (restriction z) ≠ 0) (hy : Module.IsTorsion R Y)
    {h g : R} {ξ : Fin 2 → R}
    (hh : IsLocalCharacteristic (A ⧸ R ∙ z) h)
    (hg : IsLocalCharacteristic Y g)
    (hc : ∀ i, IsLocalCharacteristic (R ⧸ R ∙ col i (restriction z))
      (col i (restriction z)))
    (hx : ∀ i, Module.IsTorsion R (X i) → IsLocalCharacteristic (X i) (ξ i)) :
    ∀ i, Associated (col i (restriction z) * g) (ξ i * h) := by
  intro i
  obtain ⟨j, hj, hjk, hk⟩ := pt i
  let e := (col i).quotKerEquivOfSurjective (surj i)
  have first : Function.Exact ((col i).comp restriction) (j.comp e.symm.toLinearMap) := by
    intro r
    change j (e.symm r) = 0 ↔ ∃ a, col i (restriction a) = r
    rw [hj]
    apply exists_congr
    intro a
    constructor
    · intro ha
      exact (congrArg e ha).trans (e.apply_symm_apply r)
    · intro ha
      apply e.injective
      exact ha.trans (e.apply_symm_apply r).symm
  have second : Function.Exact (j.comp e.symm.toLinearMap) (k i) := by
    intro x
    rw [hjk x]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨e b, congrArg j (e.symm_apply_apply b)⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e.symm r, rfl⟩
  exact poitou_tate_length rank ((col i).comp restriction) (j.comp e.symm.toLinearMap)
    (k i) first second hk hy z (nz i) hh (hc i) (hx i) hg

#print axioms signed_pt_common_global_class
end Q484.Signed
