import Q484.Unnumbered.OmegaInjectiveN6
import Q484.Unnumbered.OmegaNonzeroN6
import Q484.Curve.StollScheme
namespace Q484.Unnumbered
open WeierstrassCurve.Projective CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 1000000
theorem omegaGeneric_nonconstant (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    {L : Type} [Field L] [CharZero L] [Algebra Ω L]
    (y : (powerBaseObject E).pointsOver L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) = genericPoint (powerBaseObject E).variety.left)
    (x : (powerBaseObject E).points) :
    ¬ (c.rep L (omegaForget E y)).val ≈
       (c.rep L (omegaForget E ((powerBaseObject E).extend L x))).val := by
  intro h
  have he := omegaRep_separateN6 E c _ _ h
  let A := powerBaseObject E
  rw [he] at hy
  change x.toMul.left (fieldSpecMap Ω L (⊥ : PrimeSpectrum L)) = genericPoint A.variety.left at hy
  rw [show fieldSpecMap Ω L (⊥ : PrimeSpectrum L) = (⊥ : PrimeSpectrum Ω) from
    Subsingleton.elim (α := PrimeSpectrum Ω) _ _] at hy
  change pointSupport A.variety x.toMul = genericPoint A.variety.left at hy
  have hcl : IsClosed ({pointSupport A.variety x.toMul} : Set A.variety.left) :=
    show pointSupport A.variety x.toMul ∈ closedPoints A.variety.left from
      (stoll_support_range A.variety) ▸ Set.mem_range_self x.toMul
  have hc : closure ({genericPoint A.variety.left} : Set A.variety.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ A.variety.left).closure_genericPoint isClosed_univ
  rw [← hy, hcl.closure_eq] at hc
  have all (z : A.points) : z = x := by
    apply Additive.toMul.injective
    apply stoll_support_injective A.variety
    exact Set.mem_singleton_iff.mp (hc.symm ▸ (Set.mem_univ (pointSupport A.variety z.toMul)) :
      pointSupport A.variety z.toMul ∈ ({pointSupport A.variety x.toMul} : Set A.variety.left))
  obtain ⟨z,hz⟩ := omega_nonzero E c
  exact hz ((all z).trans (all 0).symm)

#print axioms omegaGeneric_nonconstant
end Q484.Unnumbered
