import Q484.Curve.TraceModelSimpleN7
import Q484.Curve.TraceRankProperN7
import Q484.Curve.TraceBasisRankN7
import Q484.Curve.SigmaExponentialRankCp

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj Matrix
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000

theorem traceStablePeriodRankN7 [Algebra Ω ℂ]
    (A : AbelianVariety ℚ) [Module.Finite ℤ A.points]
    (main : allPlacesAbelianLogarithm)
    (simple : simpleOnGeometricSubgroups A Ω) (rank : finrank ℤ A.points = 2)
    (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
    (p : ℕ) [Fact p.Prime] (emb : Ω →+* PadicComplex p)
    (complement : ∀ (P X : AbelianVariety Ω) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety Ω) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (periods : Basis (Fin (2*4)) ℝ (Fin 4 → ℂ))
    (stable : ∀ (g : (powerBaseObject A).variety ⟶ (powerBaseObject A).variety)
      [IsMonHom g] i, (LinearMap.toMatrix b b
        (factorDifferential (powerBaseObject A) (powerBaseObject A) g)).map
          (algebraMap Ω ℂ) *ᵥ periods i ∈ AddSubgroup.closure (Set.range periods))
    (strict : divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
          (traceBasisCp A b p emb) (PadicComplex p)) :
    letI := emb.toAlgebra
    let Γ := (modelInclusion (powerBaseObject A) A (traceIsoN7 A)).range
    let log := (powerBaseObject A).basisLog b p (PadicComplex p)
    finrank ℚ (Submodule.span ℚ (rationalTensor (powerBaseObject A).points ''
      logPreimage Γ log (PadicComplex p))) = 4 := by
  classical
  letI := emb.toAlgebra
  intro Γ log
  let inc := modelInclusion (powerBaseObject A) A (traceIsoN7 A)
  have proper : Submodule.span (PadicComplex p) (log '' (Γ : Set (powerBaseObject A).points)) ≠ ⊤ := by
    have eq : log '' (Γ : Set (powerBaseObject A).points) = Set.range (log.comp inc) := by
      ext x
      constructor
      · rintro ⟨_,⟨y,rfl⟩,rfl⟩
        exact ⟨y,rfl⟩
      · rintro ⟨y,rfl⟩
        exact ⟨inc y,⟨y,rfl⟩,rfl⟩
    rw [eq]
    exact traceRankProperN7 A.points rank (log.comp inc)
  have : Countable Ω := by
    let R (p : Polynomial ℚ) := {x : Ω | x ∈ p.aroots Ω}
    have hc : (⋃ p, R p).Countable := Set.countable_iUnion fun p =>
      (Multiset.finite_toSet (p.aroots Ω)).countable
    apply Set.countable_univ_iff.mp
    apply hc.mono
    intro x _
    obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    exact Set.mem_iUnion.mpr ⟨p, Polynomial.mem_aroots.mpr ⟨hp, hx⟩⟩
  obtain ⟨ρ,deriv⟩ := sigmaBasisDifferential (powerBaseObject A) b
    (sigmaMilneFiniteFlat (powerBaseObject A))
  have fg := sigmaPeriodFiniteEnd (powerBaseObject A) b ρ deriv
    (sigmaBasisFaithful (PadicComplex p) p (powerBaseObject A) b ρ deriv)
    periods stable (sigmaMilneFiniteFlat (powerBaseObject A))
  rcases sigmaRealRankCp (powerBaseObject A) A (traceIsoN7 A) main b p emb
      (sigmaComplementPolar complement) periods stable sigmaMilneFiniteFlat (traceModelSimpleN7 A simple) fg proper with ⟨_,eq⟩ | doubled
  · exact ((traceBasisStrictN7 A b p emb strict).2 eq.subset).elim
  · exact doubled.trans (by rw [rank])

#print axioms traceStablePeriodRankN7
end Q484.Curve




