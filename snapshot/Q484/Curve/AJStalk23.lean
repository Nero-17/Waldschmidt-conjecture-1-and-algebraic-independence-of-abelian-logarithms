import Q484.Curve.AJRational23
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.LocalRing.Etale

namespace Q484.Curve
open IsLocalRing

/-- The cotangent test uses only images of elements in the maximal ideal
of the source. Residue surjectivity is written in terms of lifts. -/
theorem ajStalk23 {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    [IsNoetherianRing S]
    (lift : ∀ s : S, ∃ r : R, s - algebraMap R S r ∈ maximalIdeal S)
    (cot : Submodule.span (ResidueField S)
      ((maximalIdeal S).toCotangent '' {s : maximalIdeal S |
        ∃ r ∈ maximalIdeal R, algebraMap R S r = s.val}) = ⊤) :
    Function.Surjective (algebraMap R S) := by
  have hgen := CotangentSpace.span_image_eq_top_iff.mp cot
  have hm : maximalIdeal S ≤ (maximalIdeal R).map (algebraMap R S) := by
    let M : Submodule S (maximalIdeal S) :=
      Submodule.comap (maximalIdeal S).subtype ((maximalIdeal R).map (algebraMap R S))
    have h : (⊤ : Submodule S (maximalIdeal S)) ≤ M := by
      rw [← hgen]
      apply Submodule.span_le.mpr
      rintro s ⟨r, hr, he⟩
      change s.val ∈ (maximalIdeal R).map (algebraMap R S)
      rw [← he]
      exact Ideal.mem_map_of_mem _ hr
    intro s hs
    exact h (show (⟨s, hs⟩ : maximalIdeal S) ∈ (⊤ : Submodule S (maximalIdeal S)) from trivial)
  have hall : (⊤ : Submodule R S) ≤ LinearMap.range (Algebra.linearMap R S) := by
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    intro s _
    obtain ⟨r, hr⟩ := lift s
    rw [Ideal.smul_top_eq_map]
    refine Submodule.mem_sup.mpr ⟨algebraMap R S r, ⟨r, rfl⟩, s - algebraMap R S r,
      ?_, by ring⟩
    exact hm hr
  intro s
  exact hall (show s ∈ (⊤ : Submodule R S) from trivial)

#print axioms ajStalk23
end Q484.Curve
