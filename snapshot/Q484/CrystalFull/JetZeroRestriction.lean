import Mathlib

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ F : Type*} [CommRing F]

noncomputable def jetZeroRestriction : MvPowerSeries (Option σ) F →+* PowerSeries F where
  toFun f := PowerSeries.mk fun n => coeff (Finsupp.single none n) f
  map_zero' := PowerSeries.ext fun n => by simp
  map_add' f g := PowerSeries.ext fun n => by simp
  map_one' := by
    classical
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_one, MvPowerSeries.coeff_one]
  map_mul' f g := by
    classical
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_bij (fun p _ => (Finsupp.single none p.1, Finsupp.single none p.2))
      ?_ ?_ ?_ ?_
    · intro p hp
      have h : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by rw [← Finsupp.single_add, h])
    · intro p _ q _ h
      exact Prod.ext (by simpa using congrArg (fun z => z.1 none) h)
        (by simpa using congrArg (fun z => z.2 none) h)
    · intro p hp
      have h : p.1 + p.2 = Finsupp.single none n :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have ht (j : σ) : p.1 (some j) = 0 ∧ p.2 (some j) = 0 := by
        simpa using congrArg (fun z => z (some j)) h
      refine ⟨(p.1 none,p.2 none), Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
      · simpa using congrArg (fun z => z none) h
      · apply Prod.ext
        · ext j
          cases j <;> simp [fun j => (ht j).1]
        · ext j
          cases j <;> simp [fun j => (ht j).2]
    · intro p _
      simp only [PowerSeries.coeff_mk]

@[simp] theorem jetZeroRestriction_coeff (f : MvPowerSeries (Option σ) F) (n : ℕ) :
    PowerSeries.coeff n (jetZeroRestriction f) = coeff (Finsupp.single none n) f :=
  PowerSeries.coeff_mk n (fun i => coeff (Finsupp.single none i) f)

theorem jetZeroRestriction_pderiv (f : MvPowerSeries (Option σ) F) :
    jetZeroRestriction (pderiv none f) = PowerSeries.derivative (jetZeroRestriction f) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [jetZeroRestriction_coeff, coeff_pderiv, Finsupp.single_eq_same, ← Finsupp.single_add,
    PowerSeries.coeff_derivative, jetZeroRestriction_coeff]

end Q484.CrystalFull
