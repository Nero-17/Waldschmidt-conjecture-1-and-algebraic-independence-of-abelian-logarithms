import Q484.HeightFull.ShortScale
import Q484.HeightFull.MarkedCurveConstants
namespace Q484.HeightFull
open Q484.Crystal Q484.HeightDisk WeierstrassCurve WeierstrassCurve.Affine NumberField
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

def integralPointMap {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (E : WeierstrassCurve F) (σ : F →+* L) :
    E.toAffine.Point →+ (E.map σ).toAffine.Point := by
  letI : Algebra F L := σ.toAlgebra
  exact Point.map (W' := E.toAffine) (Algebra.ofId F L)

theorem integralPointMap_inj {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (E : WeierstrassCurve F) (σ : F →+* L) : Function.Injective (integralPointMap E σ) := by
  letI : Algebra F L := σ.toAlgebra
  exact Point.map_injective (W' := E.toAffine) (Algebra.ofId F L)

theorem integralPointMap_coords {F L : Type} [Field F] [Field L] [DecidableEq F] [DecidableEq L]
    (E : WeierstrassCurve F) (σ : F →+* L) (P : E.toAffine.Point) :
    affineCoords (E.map σ).toAffine (integralPointMap E σ P) false = σ (affineCoords E.toAffine P false) := by
  cases P with
  | zero => exact (map_zero σ).symm
  | some x y h => rfl

theorem shortIntegralModels {K : Type} [Field K] [NumberField K] (g₂ g₃ : K) :
    ∃ M : ℕ, 0 < M ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      [he : (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).IsElliptic]
      (B : Type) [AddCommGroup B]
      (aff : B →+ (markedShort (algebraMap K F g₂) (algebraMap K F g₃)).Point),
      Function.Injective aff →
      ∀ (L : FinitePlace F → Type) [∀ v, NormedField (L v)] [∀ v, IsUltrametricDist (L v)]
        [∀ v, CharZero (L v)] [∀ v, DecidableEq (L v)] (σ : ∀ v, F →+* L v),
        (∀ v x, ‖σ v x‖ = v x) →
        ∃ W : ∀ v, WeierstrassCurve.Affine (L v), (∀ v, (W v).IsElliptic) ∧
        (∀ v, (W v).a₁ = 0) ∧ (∀ v, (W v).a₂ = 0) ∧ (∀ v, (W v).a₃ = 0) ∧
        (∀ v, ‖(W v).a₄‖ ≤ 1) ∧ (∀ v, ‖(W v).a₆‖ ≤ 1) ∧
        ∃ emb : ∀ v, B →+ (W v).Point, (∀ v, Function.Injective (emb v)) ∧
        (∀ v, ∀ P ≠ 0, v (markedX (aff P)) ≤ (v (M:F))⁻¹ ^ 2 * ‖affineCoords (W v) (emb v P) false‖) ∧
        ∀ v (N : ℕ), ‖(N:L v)‖ = v (N:F) := by
  obtain ⟨M,C,hM,_,h⟩ := markedConstantsUniform (fun i : Bool => if i then -g₂/4 else -g₃/4)
  refine ⟨M,hM,?_⟩
  intro F _ _ _ he B _ aff inj L _ _ _ _ σ norm
  let E : WeierstrassCurve F := markedShort (algebraMap K F g₂) (algebraMap K F g₃)
  letI : E.IsElliptic := he
  let a := Units.mk0 (M:F) (Nat.cast_ne_zero.mpr hM.ne')
  let v := shortScale a
  let D := v • E
  let r : E.toAffine.Point →+ D.toAffine.Point :=
    ⟨⟨traceChangePoint E v,rfl⟩,shortScaleAdd E a rfl rfl rfl⟩
  have ri : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro P e
    cases P with
    | zero => rfl
    | some x y h => exact (Point.some_ne_zero ((trace_change_iff E v x y).mpr h) e).elim
  have a1 : D.a₁ = 0 := by simp [D,v,shortScale,variableChange_def,E,markedShort]
  have a2 : D.a₂ = 0 := by simp [D,v,shortScale,variableChange_def,E,markedShort]
  have a3 : D.a₃ = 0 := by simp [D,v,shortScale,variableChange_def,E,markedShort]
  have a4 : D.a₄ = (M:F)^4 * algebraMap K F (-g₂/4) := by
    simp [D,v,shortScale,variableChange_def,E,markedShort,a,map_div₀,map_ofNat]
  have a6 : D.a₆ = (M:F)^6 * algebraMap K F (-g₃/4) := by
    simp [D,v,shortScale,variableChange_def,E,markedShort,a,map_div₀,map_ofNat]
  have bound (l : FinitePlace F) (i : Bool) (n : ℕ) :
      l ((M:F)^(n+1) * algebraMap K F (if i then -g₂/4 else -g₃/4)) ≤ 1 := by
    have hp : 0 < l (M:F) := lt_of_le_of_ne (NonnegHomClass.apply_nonneg l _)
      (Ne.symm ((map_ne_zero l).mpr (Nat.cast_ne_zero.mpr hM.ne')))
    have hs := (h F).2.2.2.1 l i
    rw [Real.exp_log (inv_pos.mpr hp)] at hs
    have hm : l (M:F) ≤ 1 := by rw [← norm,map_natCast]; exact IsUltrametricDist.norm_natCast_le_one _ _
    rw [map_mul,map_pow,pow_succ,mul_assoc]
    exact mul_le_one₀ (pow_le_one₀ hp.le hm) (mul_nonneg hp.le (NonnegHomClass.apply_nonneg l _))
      ((mul_le_mul_of_nonneg_left hs hp.le).trans_eq (mul_inv_cancel₀ hp.ne'))
  let emb (l : FinitePlace F) : B →+ (D.map (σ l)).toAffine.Point := (integralPointMap D (σ l)).comp (r.comp aff)
  refine ⟨fun l => (D.map (σ l)).toAffine,fun l => by infer_instance,
    fun l => by simp [toAffine,a1],fun l => by simp [toAffine,a2],fun l => by simp [toAffine,a3],
    fun l => ?_,fun l => ?_,emb,
    fun l _ _ h => inj (ri (integralPointMap_inj D (σ l) h)),?_,fun l N => by rw [← norm,map_natCast]⟩
  · change ‖σ l D.a₄‖ ≤ 1
    rw [norm,a4]; exact bound l true 3
  · change ‖σ l D.a₆‖ ≤ 1
    rw [norm,a6]; exact bound l false 5
  intro l P _
  change _ ≤ _ * ‖affineCoords (D.map (σ l)).toAffine (integralPointMap D (σ l) (r (aff P))) false‖
  rw [integralPointMap_coords,norm]
  have eq : affineCoords D.toAffine (r (aff P)) false = (M:F)^2 * markedX (aff P) := by
    cases aff P with
    | zero => simp [markedX]; rfl
    | some x y h => change traceChangeX v x = (M:F)^2*x; simp [traceChangeX,v,shortScale,a]
  rw [eq,map_mul,map_pow,← mul_assoc,← mul_pow,inv_mul_cancel₀ ((map_ne_zero l).mpr (Nat.cast_ne_zero.mpr hM.ne')),one_pow,one_mul]
#print axioms shortIntegralModels
end
end Q484.HeightFull






