import Q484.JointCrystal.Entry75BettiPeriods

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
open scoped TensorProduct
variable {F H : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic]
    (α : AddMonoid.End E.toAffine.Point) (b : Basis (Fin 2) ℚ H)
    (u : Module.End ℚ H)
    (cmp : (ℂ ⊗[F] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ))

set_option maxHeartbeats 1800000

theorem entry75BettiComparison [DecidableEq F]
    (natural : ∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
      (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
      (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
      transportCohomRealizes E E pull G → ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u) :
    ∃ period : transportH1 E → H →ₗ[ℚ] ℂ,
      (∀ v w, period (v + w) = period v + period w) ∧
      (∀ (a : F) v c, period (a • v) c = algebraMap F ℂ a * period v c) ∧
      (∀ [DecidableEq E.toAffine.FunctionField] (atlas : TraceAtlas E.toAffine)
        (pull : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
        (G : Module.End F (transportH1 E)), tracePullEval atlas α pull →
        transportCohomRealizes E E pull G → ∀ v c, period (G v) c = period v (u c)) ∧
      (entry75Periods E b period).det ≠ 0 := by
  let period := fun v : transportH1 E => cmp (1 ⊗ₜ[F] v)
  have add (v w : transportH1 E) : period (v + w) = period v + period w := by
    simp only [period, TensorProduct.tmul_add, map_add]
  have scal (a : F) (v : transportH1 E) (c : H) :
      period (a • v) c = algebraMap F ℂ a * period v c := by
    have he : (1 : ℂ) ⊗ₜ[F] (a • v) = algebraMap F ℂ a • ((1 : ℂ) ⊗ₜ[F] v) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
        smul_eq_mul]
    unfold period
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨period,add,scal,?_,?_⟩
  · intro inst atlas pull G hα hG v c
    have h := natural atlas pull G hα hG (1 ⊗ₜ[F] v)
    rw [LinearMap.baseChange_tmul] at h
    exact DFunLike.congr_fun h c
  let P := entry75Periods E b period
  have sep (x y : ℂ) (h₀ : P 0 0 * x + P 0 1 * y = 0)
      (h₁ : P 1 0 * x + P 1 1 * y = 0) : x = 0 ∧ y = 0 := by
    let R := (traceTransportBasis E.toAffine).equiv
    have h (v : transportH1 E) : period v (b 0) * x + period v (b 1) * y = 0 := by
      let z := R.symm v
      have decomp : v = z.1 • R (1,0) + z.2 • R (0,1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        have hz : z.1 • ((1,0) : F × F) + z.2 • ((0,1) : F × F) = z := by ext <;> simp
        rw [hz, LinearEquiv.apply_symm_apply]
      rw [decomp,add,LinearMap.add_apply,LinearMap.add_apply,scal,scal,scal,scal]
      change period (R (1,0)) (b 0) * x + period (R (1,0)) (b 1) * y = 0 at h₀
      change period (R (0,1)) (b 0) * x + period (R (0,1)) (b 1) * y = 0 at h₁
      linear_combination algebraMap F ℂ z.1 * h₀ + algebraMap F ℂ z.2 * h₁
    have all (w : ℂ ⊗[F] transportH1 E) : cmp w (b 0) * x + cmp w (b 1) * y = 0 := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w z hw hz =>
        rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
        linear_combination hw + hz
      | tmul a v =>
        have eq : a ⊗ₜ[F] v = a • ((1 : ℂ) ⊗ₜ[F] v) := by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
        rw [eq,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
        unfold period at h
        linear_combination a * h v
    have coord (j : Fin 2) := all (cmp.symm ((Algebra.ofId ℚ ℂ).toLinearMap.comp (b.coord j)))
    constructor
    · simpa [Basis.coord_apply] using coord 0
    · simpa [Basis.coord_apply] using coord 1
  change P.det ≠ 0
  rw [Matrix.det_fin_two]
  intro eq
  obtain ⟨h₀,h₁⟩ := sep (P 1 1) (-P 1 0) (by linear_combination eq) (by ring)
  obtain ⟨h₂,h₃⟩ := sep (P 0 1) (-P 0 0) (by ring) (by linear_combination -eq)
  exact one_ne_zero (sep 1 0 (by simp [neg_eq_zero.mp h₃]) (by simp [neg_eq_zero.mp h₁])).1

#print axioms entry75BettiComparison
end Q484.JointCrystal
