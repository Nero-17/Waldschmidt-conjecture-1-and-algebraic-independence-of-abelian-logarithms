import Q484.HeightFull.TwistRationalData
import Q484.HeightFull.TwistRepresentative
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus NormedSpace NumberField IsDedekindDomain Q484.Division
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem twist_sigma_unit {p : ℕ} [Fact p.Prime] (d e f x y z : ℚ_[p])
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hx : ‖x‖ = ‖d‖) (hy : ‖y‖ = ‖e‖) (hz : ‖z‖ = ‖f‖) :
    ‖(f/(d*e))/(z/(x*y))‖ = 1 := by
  rw [norm_div,norm_div,norm_div,norm_mul,norm_mul,hz,hx,hy]
  exact div_self (div_ne_zero (norm_ne_zero_iff.mpr hf)
    (mul_ne_zero (norm_ne_zero_iff.mpr hd) (norm_ne_zero_iff.mpr he)))

variable {K L I J C : Type} [Field K] [Field L] [Algebra K L] [NormedField C] [IsUltrametricDist C]
    {G B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
    {S : J → Over (Spec (.of K))} [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]

theorem twist_marked_places {p : ℕ} [Fact p.Prime]
    (a : I → (G ⟶ B)) [∀ i, IsMonHom (a i)]
    (f : ∀ j, G ⟶ S j) [∀ j, IsMonHom (f j)]
    (c : schemeTorus K J ⟶ G) (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (proj : ∀ i, c ≫ a i = 1)
    (axes : ∀ j, c ≫ f j = torusProjection K J j ≫ incl j)
    (R : schemePoints G (Over.mk (𝟙 (Spec (.of K))))) (ω : J → Kˣ)
    (embL : L →+* C) (localMap : ℚ_[p] →+* C)
    (log : ℚ_[p] → ℚ_[p]) (s D Θ tq : J → ℚ_[p]) (hs : ∀ j, s j ≠ 0) (hΘ : ∀ j, Θ j ≠ 0)
    (small : ∀ j, ‖tq j‖ ≤ twistRadius p)
    (ht : ∀ σ : L →+* C, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
          ∀ i, localMap (D i / Θ i) / σ (algebraMap K L (ω i : K)) * localMap (exp (tq i)) =
            localMap (exp (log (D i / Θ i) + tq i)))
    (coord : ∀ j, fieldRows (S j) L → L)
    (scale : ∀ j (x : fieldRows (S j) L) (t : Lˣ),
      coord j (x + Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
        coord j x * (t : L))
    (raw : ∀ σ : L →+* C, (∀ a : K, σ (algebraMap K L a) = embL (algebraMap K L a)) →
      ∀ j, σ (coord j (mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R))) =
        localMap (s j * D j))
    [NumberField K] [Algebra.IsAlgebraic K L] [IsAlgClosed L]
    (hv : markedPlace (embL.comp (algebraMap K L)) ≠ ⊥) :
    ∃ R' : schemePoints G (Over.mk (𝟙 (Spec (.of K)))),
      (∀ i, mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R') =
        mapFieldPoints (a i) (restrictPoints G (fieldPointArrow K L) R)) ∧
      ∀ (M : Type) [Field M] [NumberField M] [Algebra K M] [FiniteDimensional K M]
        [IsGalois K M] [Algebra M L] [IsScalarTower K M L],
      ∃ σ : ↥(primesOverFinset (markedPlace (embL.comp (algebraMap K L))) (𝓞 M)) → L →+* C,
      (∀ v (a : K), σ v (algebraMap K L a) = embL (algebraMap K L a)) ∧
      (∀ v, markedPlace ((σ v).comp (algebraMap M L)) = v.val) ∧
      ∀ v j, σ v (coord j (mapFieldPoints (f j) (restrictPoints G (fieldPointArrow K L) R'))) /
          localMap (s j * Θ j * exp (-tq j)) =
          localMap (exp (log (D j / Θ j) + tq j)) := by
  let ratio := fun (σ : L →+* C) j (x : fieldRows (S j) L) =>
    σ (coord j x) / localMap (s j * Θ j * exp (-tq j))
  obtain ⟨R',hr,he⟩ := twist_scheme_quotient a f c incl proj axes R ω embL localMap
    log (fun j => D j / Θ j) tq ht ratio
    (by intro σ j x t; unfold ratio; rw [scale,map_mul]; ring)
    (by
      intro σ hσ j
      unfold ratio
      rw [raw σ hσ,← map_div₀,← map_mul]
      apply congrArg localMap
      have hinv : exp (-tq j) * exp (tq j) = 1 := by
        rw [← twist_exp_plus _ _ (by rw [norm_neg]; exact small j) (small j),neg_add_cancel,exp_zero]
      have hn := left_ne_zero_of_mul_eq_one hinv
      apply (div_eq_iff (mul_ne_zero (mul_ne_zero (hs j) (hΘ j)) hn)).mpr
      rw [show D j / Θ j * exp (tq j) * (s j * Θ j * exp (-tq j)) =
            s j * (D j / Θ j * Θ j) * (exp (-tq j) * exp (tq j)) by ring,
          div_mul_cancel₀ _ (hΘ j),hinv,mul_one])
  refine ⟨R',hr,?_⟩
  intro M _ _ _ _ _ _ _
  obtain ⟨σ,hσ,place⟩ := twist_place_representatives (F := K) (M := M) embL hv
  exact ⟨σ,hσ,place,fun v => he _ (hσ v)⟩
#print axioms twist_marked_places
end
end Q484.Height
