import Q484.CrystalFull.Descend72DegreeSource33

namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72SepDegree35 {P Q S L M U : Type*} [AddGroup P] [AddGroup Q]
    [Field L] [Field M] [Field U] [Algebra L M] [Algebra L U]
    (φ : P →+ Q) (pull : M →ₐ[L] U)
    (sep : letI := pull.toRingHom.toAlgebra; Algebra.IsSeparable M U)
    (fiber : letI := pull.toRingHom.toAlgebra
             ∃ x : Q, (φ ⁻¹' ({x} : Set Q)).Nonempty ∧
               Nat.card (φ ⁻¹' ({x} : Set Q)) = Field.finSepDegree M U)
    (e : φ.ker ≃ S) (m t n : ℤ)
    (size : (Nat.card S : ℤ) = m ^ 2 + t * m + n)
    (ns : ∀ b : ℤ, b ^ 2 ≠ m ^ 2 + t * m + n) :
    letI := pull.toRingHom.toAlgebra
    ∀ b : ℤ, b ^ 2 ≠ (Module.finrank M U : ℤ) := by
  letI := pull.toRingHom.toAlgebra
  have hd : Module.finrank M U = Nat.card φ.ker := trace_fiber_degree φ pull sep fiber
  intro b
  rw [hd, Nat.card_congr e, size]
  exact ns b

#print axioms descend72SepDegree35
end Q484.CrystalFull
