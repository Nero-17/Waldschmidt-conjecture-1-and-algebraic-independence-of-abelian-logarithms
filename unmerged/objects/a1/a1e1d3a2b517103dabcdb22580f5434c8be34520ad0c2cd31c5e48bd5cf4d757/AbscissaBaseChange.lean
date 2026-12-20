import Q484.AddChange.Cost

namespace Q484.HeightFull
open Q484.AddChange NumberField Module
open scoped NumberField

variable {F K : Type*} [Field F] [Field K] [NumberField F] [NumberField K]

theorem abscissaBaseChangeAux [Algebra F K] (x : F)
    (prod : ∀ (a : Option Unit → 𝓞 F), a ≠ 0 →
      Height.mulHeight (fun i => algebraMap F K (a i : F)) =
        Height.mulHeight (fun i => (a i : F)) ^ finrank F K) :
    affineHeight (fun _ : Unit => algebraMap F K x) = affineHeight (fun _ : Unit => x) := by
  obtain ⟨n,hn,a,ha,_⟩ :=
    NumberField.exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  let y : Option Unit → 𝓞 F := fun i => i.elim n (fun _ => a)
  have hy : y ≠ 0 := by
    intro he
    have he' : (n : 𝓞 F) = 0 := congrFun he none
    exact hn (by exact_mod_cast he')
  have hf : (fun i => (y i : F)) =
      (n : F) • (fun i : Option Unit => i.elim 1 (fun _ => x)) := by
    funext i
    cases i with
    | none => simp [y]
    | some j => exact ha.symm
  have hk : (fun i => algebraMap F K (y i : F)) =
      (n : K) • (fun i : Option Unit => i.elim 1 (fun _ => algebraMap F K x)) := by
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

end Q484.HeightFull
