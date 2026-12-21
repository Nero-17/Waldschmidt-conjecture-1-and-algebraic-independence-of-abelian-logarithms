import Q484.Unnumbered.CubicDXParameterN6
import Q484.Unnumbered.OmegaFunctionTowerN6
import Q484.Curve.TranscendentalDerivation

namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

private theorem cubic_coordinate_derivation {k R F : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [CommRing R] [Algebra k R] [Field F] [Algebra R F]
    [Algebra k F] [IsScalarTower k R F] [IsFractionRing R F] [IsDomain R]
    [Algebra.EssFiniteType k F] (t : R) (d : Derivation k R R) :
    ∃ D : Derivation k F F, D (algebraMap R F t) = algebraMap R F (d t) := by
  by_cases h : IsAlgebraic k (algebraMap R F t)
  · have surj : Function.Bijective (algebraMap k (algebraicClosure k F)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    obtain ⟨a,ha⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
    have eq : algebraMap k R a = t := by
      apply IsFractionRing.injective R F
      rw [← IsScalarTower.algebraMap_apply k R F]
      exact congrArg (fun w : algebraicClosure k F => (w : F)) ha
    refine ⟨0,?_⟩
    rw [← eq,Derivation.map_algebraMap,map_zero]
    rfl
  obtain ⟨D,hD⟩ := transcendental_field_derivation (show Transcendental k (algebraMap R F t) from h)
  refine ⟨algebraMap R F (d t) • D,?_⟩
  change algebraMap R F (d t) * D (algebraMap R F t) = _
  rw [hD,mul_one]

theorem cubic_twisted_dx_local {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (A : AbelianVariety k) [IsIntegral A.variety.left]
    [Algebra k A.variety.left.functionField] [CharZero A.variety.left.functionField]
    [Algebra.EssFiniteType k A.variety.left.functionField]
    [IsScalarTower k (stollStalk A.variety A.origin) A.variety.left.functionField]
    (t w : stollStalk A.variety A.origin) (x y r : A.variety.left.functionField)
    (d : Derivation k (stollStalk A.variety A.origin) (stollStalk A.variety A.origin))
    (ht : Lie.augmentation A.variety A.origin t = 0) :
    let ι := algebraMap (stollStalk A.variety A.origin) A.variety.left.functionField
    let ε := Lie.augmentation A.variety A.origin
    ι w = (ι t)^3 - ι t*(ι w)^2 → (x/5)*ι w = ι t → (y/(5*r))*ι w = -1 →
    ∃ (D : Derivation k A.variety.left.functionField A.variety.left.functionField)
      (a : stollStalk A.variety A.origin),
      D (ι t) = ι (d t) ∧ ι a = r/2 * (D x / y) ∧ ε a = ε (d t) := by
  intro ι ε hw hx hy
  have hu : IsUnit (1 + 2*t*w) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one
      (show (1 + 2*t*w) + -(2*t*w) = 1 by ring) with h | h
    · exact h
    · have bad := (h.map ε).ne_zero
      exact (bad (by
        simp only [map_neg, map_mul, neg_eq_zero, mul_eq_zero]
        exact Or.inl (Or.inr ht))).elim
  obtain ⟨D,hD⟩ := cubic_coordinate_derivation (F := A.variety.left.functionField) t d
  obtain ⟨a,ha⟩ := cubic_twisted_dx_origin ι ε D d t w x y r ht hu hw hx hy hD
  exact ⟨D,a,hD,ha⟩

#print axioms cubic_twisted_dx_local
end Q484.Unnumbered
