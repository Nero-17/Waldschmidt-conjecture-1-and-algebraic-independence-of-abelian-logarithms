import Q484.HeightFull.AbscissaBaseChange
namespace Q484.HeightExtension
open NumberField Module Q484.AddChange
open scoped NumberField Classical
variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
set_option maxHeartbeats 1200000

variable {I : Type} [Fintype I]
private theorem abscissaArchProd (x : Option I → F) :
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
private theorem abscissaArchExtend (x : Option I → F) :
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

theorem abscissaBaseChangeAux (x : I → F)
    (prod : ∀ (a : Option I → 𝓞 F), a ≠ 0 →
      Height.mulHeight (fun i => algebraMap F K (a i : F)) =
        Height.mulHeight (fun i => (a i : F)) ^ finrank F K) :
    affineHeight (fun i => algebraMap F K (x i)) = affineHeight x := by
  have clear (s : Finset I) : ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, ∃ a : 𝓞 F, (n : F) * x i = (a : F) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨n, hn, h⟩ := ih
      obtain ⟨m, hm, a, ha, _⟩ :=
        NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow (x j)
      refine ⟨n*m, mul_ne_zero hn hm, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · refine ⟨(n : 𝓞 F) * a, ?_⟩
        push_cast
        rw [mul_assoc, ha]
      · obtain ⟨b,hb⟩ := h i hi
        refine ⟨(m : 𝓞 F) * b, ?_⟩
        push_cast
        rw [mul_comm (n : F), mul_assoc, hb]
  obtain ⟨n,hn,h⟩ := clear Finset.univ
  choose a ha using fun i => h i (Finset.mem_univ i)
  let y : Option I → 𝓞 F := fun i => i.elim n a
  have hy : y ≠ 0 := by
    intro he
    have he' : (n : 𝓞 F) = 0 := congrFun he none
    exact hn (by exact_mod_cast he')
  have hf : (fun i => (y i : F)) =
      (n : F) • (fun i : Option I => i.elim 1 x) := by
    funext i
    cases i with
    | none => simp [y]
    | some j => exact (ha j).symm
  have hk : (fun i => algebraMap F K (y i : F)) =
      (n : K) • (fun i : Option I => i.elim 1 (fun j => algebraMap F K (x j))) := by
    funext i
    have e := congrArg (algebraMap F K) (congrFun hf i)
    cases i <;> simpa only [Pi.smul_apply, smul_eq_mul, Option.elim_none, Option.elim_some,
      map_mul, map_natCast, map_one] using e
  have eq := congrArg Real.log (prod y hy)
  rw [Real.log_pow, ← Height.logHeight_eq_log_mulHeight,
    ← Height.logHeight_eq_log_mulHeight, hf, hk,
    Height.logHeight_smul_eq_logHeight _ (show (n : K) ≠ 0 by exact_mod_cast hn),
    Height.logHeight_smul_eq_logHeight _ (show (n : F) ≠ 0 by exact_mod_cast hn)] at eq
  have rank := Module.finrank_mul_finrank ℚ F K
  have hr : (finrank F K : ℝ) ≠ 0 := by
    have : finrank F K ≠ 0 := by
      intro he
      rw [he, mul_zero] at rank
      exact (Module.finrank_pos (R := ℚ) (M := K)).ne rank
    exact_mod_cast this
  unfold affineHeight
  rw [eq, ← rank, Nat.cast_mul, mul_comm (finrank ℚ F : ℝ), mul_div_mul_left _ _ hr]

theorem abscissaBaseChange (x : I → F) :
    affineHeight (fun i => algebraMap F K (x i)) = affineHeight x := by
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
end Q484.HeightExtension

