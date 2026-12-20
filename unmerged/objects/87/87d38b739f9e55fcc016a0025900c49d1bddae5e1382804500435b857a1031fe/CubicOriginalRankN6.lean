import Q484.Unnumbered.OmegaSectionsN6
import Q484.Unnumbered.OmegaFunctionTowerN6
import Q484.Unnumbered.OmegaKrullDimN6
import Q484.Unnumbered.OmegaQuotientValuesN6
import Q484.Unnumbered.CubicChartRankN6
import Q484.Unnumbered.CubicStollN6
import Q484.Unnumbered.CubicPresentationDimN6
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3600000
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm
theorem cubic_original_rankN6 [DecidableEq Ω] (P : CubicPresentation) (nl : ShortNagellLutz)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    ∃ C : (powerBaseObject P.E).parameters (Fin 1),
    (powerBaseObject P.E).goodParameters C ∧ ∃ log : (powerBaseObject P.E).points →+ (Fin 1 → L),
      (powerBaseObject P.E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (P.c.coordinates.t Ω).symm.trans (extendedPoints P.E)
        let u := log (e x) 0
        let v := log (e (ellipticCM algebraicI algebraicI_sq x)) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ (counterMatrix u v).rank = 1 ∧
          structuralRank ℚ (counterMatrix u v) = 2 := by

  letI := stoll_variety_irreducible (powerBaseObject P.E)
  letI : AlgebraicGeometry.IsReduced (powerBaseObject P.E).variety.left :=
    reduced_smooth_scheme (powerBaseObject P.E).variety.hom
  letI : AlgebraicGeometry.IsIntegral (powerBaseObject P.E).variety.left :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨ch,alg,y,hf,_⟩ := omegaSections P.E P.c
  obtain ⟨_,tower,ft⟩ := omegaFunctionTower P.E P.c y hf
  obtain ⟨V,hv,t,good,vals⟩ := omegaQuotientValuesN6 P.E P.c
    (omegaKrullDimN6 P) (cubicPresentationDimN6 P)
  refine ⟨cubicYChart (powerBaseObject P.E) V hv t,
    cubic_chart_rankN6 P.E P.c nl V hv t ?_ good p L⟩
  intro x hx
  exact (vals x hx).trans (P.c.parameter ((extendedPoints P.E).symm x))

#print axioms cubic_original_rankN6
end
end Q484.Unnumbered
