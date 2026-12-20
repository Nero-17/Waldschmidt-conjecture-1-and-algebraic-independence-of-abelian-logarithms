import Q484.Unnumbered.CubicPresentationRankN6
import Q484.Unnumbered.ClosedStollN6
import Q484.Main.ProjectiveCoordinates
namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry Q484.TenBridge
open Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
theorem cubic_closed_rankN6 [DecidableEq Ω] (P : CubicPresentation) (nl : ShortNagellLutz)
    (e : (powerBaseObject P.E).variety.left ⟶ space (Fin 3) Ω) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) Ω = (powerBaseObject P.E).variety.hom)
    (point : ∀ x : (powerBaseObject P.E).points,
      let v := (P.c.rep Ω ((extendedPoints P.E).symm x)).val
      ∃ i : Fin 3, ∃ hi : pointSupport (powerBaseObject P.E).variety x.toMul ∈ e ⁻¹ᵁ U Ω i,
        v i ≠ 0 ∧ ∀ j, sectionValue (U Ω i) (sectionEquiv Ω i (ratio Ω i j))
          (x.toMul.left ≫ e) hi = v j / v i)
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
  refine cubic_presentation_rankN6 P nl ?_ p L
  apply closed_stoll P.E P.c e he
  · intro x j
    obtain ⟨i,hi,hv,hval⟩ := point x
    have hn := eval_nonzero (x.toMul.left ≫ e) (sectionEquiv Ω i (ratio Ω i j)) hi
    rw [ratio_basicOpen,hval] at hn
    exact ⟨fun hj => (div_ne_zero_iff.mp (hn.mpr ⟨hi,hj⟩)).1,
      fun hj => (hn.mp (div_ne_zero hj hv)).2⟩
  · intro x j hj k
    obtain ⟨i,hi,hv,hval⟩ := point x
    let y := x.toMul.left ≫ e
    have ho : y (⊥ : PrimeSpectrum Ω) ∈ overlap Ω i j := by
      rw [overlap_eq]
      exact ⟨hi,hj⟩
    have hn := eval_nonzero y (sectionEquiv Ω i (ratio Ω i j)) hi
    rw [ratio_basicOpen] at hn
    have hn' := hn.mpr ⟨hi,hj⟩
    change sectionValue _ _ (x.toMul.left ≫ e) _ ≠ 0 at hn'
    rw [hval] at hn'
    have hj' := (div_ne_zero_iff.mp hn').1
    have hm (a b : Γ(space (Fin 3) Ω, overlap Ω i j)) :
        sectionValue _ (a*b) y ho = sectionValue _ a y ho * sectionValue _ b y ho := by
      unfold sectionValue
      rw [map_mul,map_mul]
    have h := congrArg (fun s : Γ(space (Fin 3) Ω, overlap Ω i j) =>
      sectionValue (overlap Ω i j) s y ho) (ratio_transition Ω i j k)
    rw [hm] at h
    unfold ratioRes at h
    rw [eval_restrict,eval_restrict,eval_restrict] at h
    unfold y at h
    rw [hval,hval] at h
    have hp := sectionValue_pullLE e (U Ω j) (e ⁻¹ᵁ U Ω j) le_rfl
      (sectionEquiv Ω j (ratio Ω j k)) x.toMul.left hj
    rw [Scheme.Hom.appLE_eq_app] at hp
    refine hp.trans ?_
    apply mul_left_cancel₀ hn'
    rw [← h]
    field_simp
#print axioms cubic_closed_rankN6
end
end Q484.Unnumbered

