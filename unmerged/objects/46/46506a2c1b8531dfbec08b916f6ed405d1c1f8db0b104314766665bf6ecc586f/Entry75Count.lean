import Q484.Crystal.TraceFiberDegree
import Q484.SingleCrystal.Frobenius

namespace Q484.JointCrystal
variable {P R F : Type*} [AddCommGroup P] [Field F]

theorem entry75KernelCount (φ : P →+ P) (i : R → P) (hi : Function.Injective i)
    (fixed : ∀ x, φ x = x ↔ x ∈ Set.range i) :
    Nat.card (AddMonoidHom.id P - φ).ker = Nat.card R := by
  have eq : ((AddMonoidHom.id P - φ).ker : Set P) = Set.range i := by
    ext x
    change x - φ x = 0 ↔ _
    rw [sub_eq_zero, eq_comm, fixed]
  change Nat.card ↥((AddMonoidHom.id P - φ).ker : Set P) = _
  rw [eq]
  exact Nat.card_congr (Equiv.ofInjective i hi).symm

theorem entry75CountTrace {p n : ℕ} (A : Matrix (Fin 2) (Fin 2) F)
    (hp : A.det = (p : F)) (hd : (1-A).det = (n : F)) :
    A.trace = (((p : ℤ) + 1 - n : ℤ) : F) := by
  push_cast
  rw [← hp, ← hd]
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  <;> ring

theorem entry75Count {L M U : Type*} [Field L] [Field M] [Field U]
    [Algebra L M] [Algebra L U] (φ : P →+ P) (i : R → P) (hi : Function.Injective i)
    (fixed : ∀ x, φ x = x ↔ x ∈ Set.range i) (pull : M →ₐ[L] U)
    (sep : letI := pull.toRingHom.toAlgebra; Algebra.IsSeparable M U)
    (fiber : letI := pull.toRingHom.toAlgebra
             ∃ q : P, ((AddMonoidHom.id P - φ) ⁻¹' ({q} : Set P)).Nonempty ∧
               Nat.card ((AddMonoidHom.id P - φ) ⁻¹' ({q} : Set P)) = Field.finSepDegree M U)
    {p : ℕ} (A : Matrix (Fin 2) (Fin 2) F) (hp : A.det = (p : F))
    (hd : letI := pull.toRingHom.toAlgebra; (1-A).det = (Module.finrank M U : F)) :
    A.trace = (((p : ℤ) + 1 - Nat.card R : ℤ) : F) := by
  letI := pull.toRingHom.toAlgebra
  apply entry75CountTrace A hp
  rw [← entry75KernelCount φ i hi fixed,
    ← Q484.Crystal.trace_fiber_degree (AddMonoidHom.id P - φ) pull sep fiber]
  exact hd

theorem entry75IntegerTrace [CharZero F] {p n : ℕ} {a : ℤ}
    (A : Matrix (Fin 2) (Fin 2) F) (ha : A.trace = (a : F))
    (hp : A.det = (p : F)) (hd : (1-A).det = (n : F)) :
    a = (p : ℤ) + 1 - n := by
  exact Int.cast_injective (R := F) (ha.symm.trans (entry75CountTrace A hp hd))

#print axioms entry75Count
#print axioms entry75IntegerTrace
end Q484.JointCrystal
