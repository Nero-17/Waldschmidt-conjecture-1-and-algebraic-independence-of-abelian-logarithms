import Q484.HeightFull.AbscissaBaseChange
namespace Q484.HeightFull
open NumberField Module Q484.AddChange
open scoped NumberField Classical
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
set_option maxHeartbeats 1200000

private theorem abscissaArchProd (x : Option Unit → F) :
    (∏ w : InfinitePlace F, (⨆ i, w (x i)) ^ w.mult) =
      ∏ φ : F →+* ℂ, (⨆ i, ‖φ (x i)‖) := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (x i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h (φ : F →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (⨆ i, ‖φ (x i)‖) = ⨆ i, w (x i) := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

variable [Algebra F K]
private theorem abscissaArchExtend (x : Option Unit → F) :
    (∏ φ : K →+* ℂ, (⨆ i, ‖φ (algebraMap F K (x i))‖)) =
      (∏ ψ : F →+* ℂ, (⨆ i, ‖ψ (x i)‖)) ^ finrank F K := by
  letI : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  let r := fun φ : K →+* ℂ => φ.comp (algebraMap F K)
  change (∏ φ : K →+* ℂ, (⨆ i, ‖r φ (x i)‖)) = _
  rw [← Fintype.prod_fiberwise' r (fun ψ => ⨆ i, ‖ψ (x i)‖), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  letI := ψ.toAlgebra
  let e : {φ : K →+* ℂ // r φ = ψ} ≃ (K →ₐ[F] ℂ) :=
    { toFun := fun φ => { φ.val with commutes' := fun a => DFunLike.congr_fun φ.property a }
      invFun := fun φ => ⟨φ.toRingHom, RingHom.ext fun a => φ.commutes a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_congr e, AlgHom.card]

theorem abscissaBaseChange (x : F) :
    affineHeight (fun _ : Unit => algebraMap F K x) = affineHeight (fun _ : Unit => x) := by
  apply abscissaBaseChangeAux x
  intro a ha
  let b := fun i => algebraMap (𝓞 F) (𝓞 K) (a i)
  have hF : (fun i => (a i : F)) ≠ 0 := by
    intro h
    apply ha
    funext i
    exact Subtype.ext (congrFun h i)
  have hK : (fun i => algebraMap F K (a i : F)) ≠ 0 := by
    intro h
    apply hF
    funext i
    exact (map_eq_zero_iff _ (algebraMap F K).injective).mp (congrFun h i)
  have hb : b ≠ 0 := by
    intro h
    apply hK
    funext i
    exact congrArg (fun c : 𝓞 K => (c : K)) (congrFun h i)
  have hn : Ideal.absNorm (Ideal.span (Set.range b)) =
      Ideal.absNorm (Ideal.span (Set.range a)) ^ finrank F K := by
    rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.absNorm_algebraMap,
      Ideal.map_span, ← Set.range_comp]
    rfl
  have hf := NumberField.absNorm_mul_finprod_finitePlace_eq_one ha
  have hk := NumberField.absNorm_mul_finprod_finitePlace_eq_one hb
  rw [hn, Nat.cast_pow] at hk
  rw [NumberField.mulHeight_eq hK, NumberField.mulHeight_eq hF, abscissaArchProd,
    abscissaArchProd, abscissaArchExtend, mul_pow]
  congr 1
  exact (inv_eq_of_mul_eq_one_right hk).symm.trans
    (inv_eq_of_mul_eq_one_right (by rw [← mul_pow,hf,one_pow]))

#print axioms abscissaBaseChange
end Q484.HeightFull
