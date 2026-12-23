import Mathlib

namespace Q484.Mixed
open Polynomial

set_option backward.isDefEq.respectTransparency.types false in
theorem u11RadGoodStep {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (hu : IsUnit (N : R)) (a : R) (ha : IsUnit a) :
    Algebra.Etale R (AdjoinRoot (X ^ N - C a)) := by
  let f : R[X] := X ^ N - C a
  let P : StandardEtalePair R :=
    ⟨f, monic_X_pow_sub_C a hN.ne', derivative f, 1, 0, 1, by simp⟩
  have rootPower : AdjoinRoot.root f ^ N = algebraMap R (AdjoinRoot f) a := by
    have h : aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval (AdjoinRoot.root f) (X ^ N - C a) = 0 at h
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h
  have rootUnit : IsUnit (AdjoinRoot.root f) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ hN.ne')
    rw [rootPower]
    exact ha.map _
  have du : IsUnit (AdjoinRoot.mk f (derivative f)) := by
    rw [← AdjoinRoot.aeval_eq]
    change IsUnit (aeval (AdjoinRoot.root f) (derivative (X ^ N - C a)))
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, map_mul,
      map_natCast, map_pow, aeval_X]
    have un : IsUnit (N : AdjoinRoot f) := by
      simpa using hu.map (algebraMap R (AdjoinRoot f))
    rw [map_natCast]
    exact un.mul (rootUnit.pow (N - 1))
  let e := IsLocalization.atUnit (AdjoinRoot f)
    (Localization.Away (AdjoinRoot.mk f (derivative f))) _ du
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))

theorem u11RadGoodTower {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (hu : IsUnit (N : R)) (T : ℕ → Type*) [∀ i, CommRing (T i)]
    [∀ i, Algebra R (T i)] [∀ i, Algebra (T i) (T (i+1))]
    [∀ i, IsScalarTower R (T i) (T (i+1))]
    (base : R ≃ₐ[R] T 0) (m : ℕ)
    (steps : ∀ i < m, ∃ a : T i, IsUnit a ∧
      Nonempty (AdjoinRoot (X ^ N - C a) ≃ₐ[T i] T (i+1))) :
    Algebra.FormallyEtale R (T m) ∧ Algebra.FinitePresentation R (T m) := by
  have tower : ∀ j ≤ m, Algebra.Etale R (T j) := by
    intro j
    induction j with
    | zero => exact fun _ => Algebra.Etale.of_equiv base
    | succ i ih =>
      intro hi
      obtain ⟨a,ha,⟨e⟩⟩ := steps i hi
      letI : Algebra.Etale R (T i) := ih (by omega)
      have un : IsUnit (N : T i) := by simpa using hu.map (algebraMap R (T i))
      letI := u11RadGoodStep hN un a ha
      letI : Algebra.Etale (T i) (T (i+1)) := Algebra.Etale.of_equiv e
      exact Algebra.Etale.comp R (T i) (T (i+1))
  letI := tower m le_rfl
  exact ⟨inferInstance, inferInstance⟩

#print axioms u11RadGoodStep
#print axioms u11RadGoodTower
end Q484.Mixed
