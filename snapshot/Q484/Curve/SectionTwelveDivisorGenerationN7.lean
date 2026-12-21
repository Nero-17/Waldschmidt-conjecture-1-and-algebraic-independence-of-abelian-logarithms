import Q484.Curve.StollScheme

namespace Q484.Curve

/-- A degree-zero representative gives generation by differences with one fixed base point.
The realization of divisor classes as points is an input. -/
theorem sectionTwelveDivisorGenerationN7 {X J : Type*} [AddCommGroup J]
    (a : X → J) (o : X)
    (rep : ∀ z : J, ∃ d : X →₀ ℤ, d.sum (fun _ n => n) = 0 ∧
      d.sum (fun x n => n • a x) = z)
    (H : AddSubgroup J) (contains : ∀ x, a x - a o ∈ H) : H = ⊤ := by
  classical
  apply top_unique
  intro z _
  obtain ⟨d,hdeg,hrep⟩ := rep z
  have hm : (∑ x ∈ d.support, d x • (a x - a o)) ∈ H :=
    H.sum_mem fun x _ => H.zsmul_mem (contains x) (d x)
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at hm
  change (∑ x ∈ d.support, d x) = 0 at hdeg
  change (∑ x ∈ d.support, d x • a x) = z at hrep
  rw [hrep, hdeg, zero_smul, sub_zero] at hm
  exact hm

#print axioms sectionTwelveDivisorGenerationN7
end Q484.Curve
