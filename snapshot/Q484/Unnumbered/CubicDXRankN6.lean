import Q484.Unnumbered.CubicOriginalRankN6

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3600000
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm

/-- For x' = x/5, y' = y/(5r), the differential dx/y is (2/r) dx'/(2y'). -/
theorem cubic_dx_rankN6 [DecidableEq Ω] (P : CubicPresentation) (nl : ShortNagellLutz)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    ∃ C : (powerBaseObject P.E).parameters (Fin 1),
    (powerBaseObject P.E).goodParameters C ∧ ∃ log : (powerBaseObject P.E).points →+ (Fin 1 → L),
      (powerBaseObject P.E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (P.c.coordinates.t Ω).symm.trans (extendedPoints P.E)
        let u := (2 / algebraMap Ω L r) * log (e x) 0
        let v := (2 / algebraMap Ω L r) * log (e (ellipticCM algebraicI algebraicI_sq x)) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ (counterMatrix u v).rank = 1 ∧
          structuralRank ℚ (counterMatrix u v) = 2 := by
  obtain ⟨C,good,log,hn,main⟩ := cubic_original_rankN6 P nl p L
  refine ⟨C,good,log,hn,?_⟩
  intro r hr x e u v
  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have hmap : algebraMap Ω L r ≠ 0 := (map_ne_zero_iff (algebraMap Ω L)
    (algebraMap Ω L).injective).mpr hr0
  have hu : u ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) hmap) (main r hr).1
  have hv : v = algebraMap Ω L algebraicI * u := by
    exact (congrArg (fun z : L => (2 / algebraMap Ω L r) * z) (main r hr).2.1).trans
      (mul_left_comm _ _ _)
  have hi : (algebraMap Ω L algebraicI)^2 = -1 := by
    rw [← map_pow, algebraicI_sq, map_neg, map_one]
  refine ⟨hu,hv,?_⟩
  rw [hv]
  have li := counter_linearIndependent hu hi
  exact ⟨li,counter_rank_one hu hi,counter_structural _ _ li⟩

#print axioms cubic_dx_rankN6
end
end Q484.Unnumbered
