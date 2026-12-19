import Q484.JointCrystal.Entry75BettiComparison

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
open scoped TensorProduct
set_option maxHeartbeats 1800000

theorem entry75BettiPairing {F H : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic] (b : Basis (Fin 2) ℚ H)
    (G : Module.End F (transportH1 E)) (u : Module.End ℚ H)
    (pair : (ℂ ⊗[F] transportH1 E) →ₗ[ℂ] (ℂ ⊗[ℚ] H) →ₗ[ℂ] ℂ)
    (sep : ∀ z, (∀ y, pair z y = 0) → z = 0)
    (nat : ∀ v c, pair (1 ⊗ₜ[F] G v) (1 ⊗ₜ[ℚ] c) =
      pair (1 ⊗ₜ[F] v) (1 ⊗ₜ[ℚ] u c)) :
    ∃ cmp : (ℂ ⊗[F] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ),
      ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u := by
  let ev : (ℂ ⊗[F] transportH1 E) →ₗ[ℂ] (H →ₗ[ℚ] ℂ) :=
    { toFun := fun z => ((pair z).restrictScalars ℚ).comp (TensorProduct.mk ℚ ℂ H 1)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have eval (z : ℂ ⊗[F] transportH1 E) (c : H) : ev z c = pair z (1 ⊗ₜ[ℚ] c) := rfl
  have inj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply sep
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add p q hp hq => rw [map_add,hp,hq,add_zero]
    | tmul a c =>
      have h : a ⊗ₜ[ℚ] c = a • ((1 : ℂ) ⊗ₜ[ℚ] c) := by
        rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rw [h,map_smul,← eval,hz,LinearMap.zero_apply,smul_zero]
  let coords : (ℂ ⊗[F] transportH1 E) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun z j => ev z (b j)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have ci : Function.Injective coords := by
    intro z w h
    apply inj
    apply b.ext
    exact fun j => congrFun h j
  have dim : finrank ℂ (ℂ ⊗[F] transportH1 E) = finrank ℂ (Fin 2 → ℂ) := by
    rw [Module.finrank_baseChange, ← (traceTransportBasis E.toAffine).equiv.finrank_eq,
      Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self]
  haveI : FiniteDimensional F (transportH1 E) :=
    Module.Finite.equiv (traceTransportBasis E.toAffine).equiv
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := coords) dim).mp ci
  have sur : Function.Surjective ev := by
    intro f
    obtain ⟨z,hz⟩ := onto (fun i => f (b i))
    exact ⟨z, b.ext fun i => congrFun hz i⟩
  refine ⟨LinearEquiv.ofBijective ev ⟨inj,sur⟩, ?_⟩
  intro z
  ext c
  change ev (G.baseChange ℂ z) c = ev z (u c)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hp,hq]
  | tmul a v =>
    have h : a ⊗ₜ[F] v = a • ((1 : ℂ) ⊗ₜ[F] v) := by
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [h,map_smul,LinearMap.baseChange_tmul,map_smul,map_smul,
      LinearMap.smul_apply,LinearMap.smul_apply,eval,eval,nat]

#print axioms entry75BettiPairing
end Q484.JointCrystal
