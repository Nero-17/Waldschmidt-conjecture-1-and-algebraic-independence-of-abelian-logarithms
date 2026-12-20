import Q484.Crystal.ExceptionAndreColumn

namespace Q484.Crystal
open Q484.JointCrystal Module
variable {K E H : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup H] [Module K H]

/-- The projective Betti coordinates of any nonzero vector of the Hodge
line give the very same exceptional locus, including the point at infinity. -/
theorem exceptionHodgeOriginN6 (k : Type) [Field k] [Algebra k K]
    (w : Basis (Fin 2) K E) (b : Basis (Fin 2) K H) (e : E ≃ₗ[K] H)
    (L : Submodule K E) (hL : L = Submodule.span K {w 0})
    (v : E) (hv : v ∈ L) (hn : v ≠ 0) :
    (∃ (c : K) (a : Fin 2 → k), c ≠ 0 ∧
      ∀ i, b.dualBasis i (e v) = c * algebraMap k K (a i)) ↔
      b.dualBasis 0 (e (w 0)) = 0 ∨
      b.dualBasis 1 (e (w 0)) / b.dualBasis 0 (e (w 0)) ∈ Set.range (algebraMap k K) := by
  rw [hL] at hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have ht : t ≠ 0 := by
    intro hz
    exact hn (by rw [hz, zero_smul])
  have col (i : Fin 2) : b.dualBasis i (e (t • w 0)) =
      t * LinearMap.toMatrix w b e.toLinearMap i 0 := by
    simp [LinearMap.toMatrix_apply, Basis.dualBasis_apply]
  rw [← exceptionAndreColumn k w b e]
  constructor
  · rintro ⟨c,a,hc,ha⟩
    refine ⟨c / t,a,div_ne_zero hc ht,?_⟩
    intro i
    apply mul_left_cancel₀ ht
    rw [← col i,ha i,← mul_assoc,mul_div_cancel₀ _ ht]
  · rintro ⟨c,a,hc,ha⟩
    refine ⟨t * c,a,mul_ne_zero ht hc,?_⟩
    intro i
    rw [col i,ha i,mul_assoc]

#print axioms exceptionHodgeOriginN6
end Q484.Crystal
