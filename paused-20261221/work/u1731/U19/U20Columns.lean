import Q484.Unnumbered.CubicNaturalRankN6
import Q484.Rank.CounterProduct
import Q484.Unnumbered.CubicFromCoordinatesN6
import Q484.Unnumbered.CubicOriginalRankDimN6

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3600000
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm

theorem cubic_columns_rankN6 (E : AbelianVariety ℚ) (c : EllipticCoordinates E)
    (hdim : Module.finrank Ω (lieSpace (powerBaseObject E).variety
      (powerBaseObject E).origin) = 1) (nl : ShortNagellLutz)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    ∃ C : (powerBaseObject E).parameters (Fin 1),
    (powerBaseObject E).goodParameters C ∧ ∃ log : (powerBaseObject E).points →+ (Fin 1 → L),
      (powerBaseObject E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.t Ω).symm.trans (extendedPoints E)
        let u := log (e x) 0
        let v := log (e (ellipticCM algebraicI algebraicI_sq x)) 0
        let M := Matrix.of fun i j => log (counterColumns (e x)
          (e (ellipticCM algebraicI algebraicI_sq x)) j i) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ M.rank = 1 ∧ structuralRank ℚ M = 2 := by
  obtain ⟨C,hC,log,hn,hrank⟩ := cubic_natural_rankN6 E c hdim nl p L
  refine ⟨C,hC,log,hn,?_⟩
  intro r hr x e u v M
  let l : (powerBaseObject E).points →+ L :=
    { toFun := fun z => log z 0
      map_zero' := by simp
      map_add' := by intros; simp }
  have hm : M = counterMatrix u v :=
    counter_product l (e x) (e (ellipticCM algebraicI algebraicI_sq x))
  rw [hm]
  exact hrank r hr
end
end Q484.Unnumbered
