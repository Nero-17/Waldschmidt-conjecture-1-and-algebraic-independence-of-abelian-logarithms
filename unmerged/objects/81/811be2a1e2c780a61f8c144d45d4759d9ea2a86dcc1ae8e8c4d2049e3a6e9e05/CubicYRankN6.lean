import Q484.Unnumbered.CubicYN6
import Q484.Unnumbered.DifferentialN6
import Q484.Unnumbered.ParameterGoodN6
import Q484.Unnumbered.DifferentialSignN6
import Q484.Curve.StollChart

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)


theorem cubic_y_rankN6 (nl : Q484.TenBridge.ShortNagellLutz)
    (U : (powerBaseObject E).variety.left.Opens) (hu : pointSupport (powerBaseObject E).variety (powerBaseObject E).origin ∈ U)
    (t w : Γ((powerBaseObject E).variety.left,U))
    (dim : Module.finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1)
    (val : ∀ (x : (powerBaseObject E).points) (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ U),
      let P := c.rep Ω ((extendedPoints E).symm x)
      sectionValue U t x.toMul.left hx = -P.val 0 / P.val 1)
    (curve : w = t ^ 3 - t * w ^ 2)
    (gen : ∀ a : Lie.localRing (powerBaseObject E).variety (powerBaseObject E).origin,
      ∃ (b : Ω) (r s : Lie.localRing (powerBaseObject E).variety (powerBaseObject E).origin),
        a = Lie.constants (powerBaseObject E).variety (powerBaseObject E).origin b + r * (cubicYChart (powerBaseObject E) U hu t).germ 0 +
          s * (cubicYChart (powerBaseObject E) U hu w).germ 0)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    let C := cubicYChart (powerBaseObject E) U hu t
    (powerBaseObject E).goodParameters C ∧ ∃ log : (powerBaseObject E).points →+ (Fin 1 → L),
      (powerBaseObject E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
        let u := log (e x) 0
        let v := log (e (ellipticCM algebraicI algebraicI_sq x)) 0
        u ≠ 0 ∧ v = algebraMap Ω L algebraicI * u ∧
          LinearIndependent ℚ ![u,v] ∧ (counterMatrix u v).rank = 1 ∧
          structuralRank ℚ (counterMatrix u v) = 2 := by
  intro C
  obtain ⟨hc,log,hn,eq⟩ := cubic_y_positive E c U hu t w dim val curve gen p L
  refine ⟨hc,log,hn,?_⟩
  intro r hr x e u v
  have hinf : ∀ n : ℤ, n • x = 0 → n = 0 :=
    counterTwist_infinite r hr (Q484.TenBridge.nagellLutz_specialize nl)
  have hne : u ≠ 0 := by
    intro hz
    apply nonTorsionLog _ p C hc log hn (e x) (fun n h => hinf n (e.injective (by
      rw [map_zsmul, map_zero]; exact h)))
    funext j
    rw [Subsingleton.elim j 0]
    exact hz
  have hsq : (algebraMap Ω L algebraicI)^2 = -1 := by
    rw [← map_pow, algebraicI_sq, map_neg, map_one]
  have hv : v = algebraMap Ω L algebraicI * u := eq r hr
  rw [hv]
  have li := counter_linearIndependent hne hsq
  exact ⟨hne,rfl,li,counter_rank_one hne hsq,counter_structural _ _ li⟩
#print axioms cubic_y_rankN6
end
end Q484.Unnumbered


