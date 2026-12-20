import Q484.Unnumbered.CubicStollN6
import Q484.Unnumbered.CubicPresentationDimN6
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 3600000
theorem cubic_presentation_rankN6 [DecidableEq Ω] (P : CubicPresentation) (nl : ShortNagellLutz)
    (emb : stollProjectiveEmbedding (powerBaseObject P.E)
      (fun x => (P.c.rep Ω ((extendedPoints P.E).symm x)).val))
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
  obtain ⟨U,hu,t,w,val,curve,aff,alg⟩ := cubic_stoll_y_chart P.E P.c emb
  exact ⟨cubicYChart (powerBaseObject P.E) U hu t,
    cubic_y_affine_rankN6 P.E P.c nl U hu t w (cubicPresentationDimN6 P) val curve aff alg p L⟩
#print axioms cubic_presentation_rankN6
end
end Q484.Unnumbered
