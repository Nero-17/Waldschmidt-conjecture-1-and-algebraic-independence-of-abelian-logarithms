import Q484.Unnumbered.CubicPresentationDimN6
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

theorem cubic_presentation_columnsU20 [DecidableEq Ω] (P : CubicPresentation) (nl : ShortNagellLutz)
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
        let M := Matrix.of fun i j => log (counterColumns (e x)
          (e (ellipticCM algebraicI algebraicI_sq x)) j i) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ M.rank = 1 ∧ structuralRank ℚ M = 2 := by
  obtain ⟨C,hC,log,hn,hrank⟩ := cubic_natural_rankN6 P.E P.c.coordinates
    (cubicPresentationDimN6 P) nl p L
  refine ⟨C,hC,log,hn,?_⟩
  intro r hr x e u v M
  let l : (powerBaseObject P.E).points →+ L :=
    { toFun := fun z => log z 0
      map_zero' := by simp
      map_add' := by intros; simp }
  have hm : M = counterMatrix u v :=
    counter_product l (e x) (e (ellipticCM algebraicI algebraicI_sq x))
  rw [hm]
  exact hrank r hr
end
end Q484.Unnumbered
