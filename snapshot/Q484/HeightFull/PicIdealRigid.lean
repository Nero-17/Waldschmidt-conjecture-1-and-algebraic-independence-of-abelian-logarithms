import Mathlib
namespace Q484.HeightFull
open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem picIdealRigidBasis (hd : Module.finrank K V = 1) (v : V) (hv : v ≠ 0) :
    ∃ b : V ≃ₗ[K] K, b v = 1 := by
  let e : V ≃ₗ[K] K := LinearEquiv.ofFinrankEq V K (by simpa using hd)
  have hn := (map_ne_zero_iff e e.injective).mpr hv
  refine ⟨e.trans (LinearEquiv.smulOfNeZero K K (e v) hn).symm, ?_⟩
  change (e v)⁻¹ * e v = 1
  exact inv_mul_cancel₀ hn

theorem picIdealRigidExtend (v : V) (b : V ≃ₗ[K] K) (hb : b v = 1)
    (F W : Type) [Field F] [Algebra K F] [AddCommGroup W] [Module F W]
    [Module K W] [IsScalarTower K F W] [FiniteDimensional F W]
    (j : V →ₗ[K] W) (hj : Function.Injective j) (hd : Module.finrank F W = 1) :
    ∃ c : W ≃ₗ[F] F, (∀ z, c (j z) = algebraMap K F (b z)) ∧
      ∀ l : Fˣ, c.symm (l : F) = (l : F) • j v := by
  have hv : v ≠ 0 := by intro h; rw [h,map_zero] at hb; exact zero_ne_one hb
  obtain ⟨c,hc⟩ := picIdealRigidBasis hd (j v) ((map_ne_zero_iff j hj).mpr hv)
  refine ⟨c,?_,?_⟩
  · intro z
    have hz : b z • v = z := by
      apply b.injective
      rw [map_smul,hb,smul_eq_mul,mul_one]
    have h : j z = algebraMap K F (b z) • j v := by
      rw [algebraMap_smul,← map_smul,hz]
    rw [h,map_smul,hc,smul_eq_mul,mul_one]
  · intro l
    apply c.injective
    rw [LinearEquiv.apply_symm_apply,map_smul,hc,smul_eq_mul,mul_one]

theorem picIdealRigid (hd : Module.finrank K V = 1) :
    ∃ v : V, v ≠ 0 ∧ ∃ b : V ≃ₗ[K] K, b v = 1 ∧
      ∀ (F W : Type) [Field F] [Algebra K F] [AddCommGroup W] [Module F W]
        [Module K W] [IsScalarTower K F W] [FiniteDimensional F W],
        ∀ j : V →ₗ[K] W, Function.Injective j → Module.finrank F W = 1 →
          ∃ c : W ≃ₗ[F] F, (∀ z, c (j z) = algebraMap K F (b z)) ∧
            ∀ l : Fˣ, c.symm (l : F) = (l : F) • j v := by
  let b : V ≃ₗ[K] K := LinearEquiv.ofFinrankEq V K (by simpa using hd)
  have h : b (b.symm 1) = 1 := b.apply_symm_apply _
  refine ⟨b.symm 1,?_,b,h,?_⟩
  · intro he
    rw [he,map_zero] at h
    exact zero_ne_one h
  · intro F W _ _ _ _ _ _ _ j hj hw
    exact picIdealRigidExtend _ b h F W j hj hw

open scoped TensorProduct

theorem picIdealRigidRing (v : V) (b : V ≃ₗ[K] K) (hb : b v = 1)
    (R : Type) [CommRing R] [Algebra K R] :
    ∃ c : (R ⊗[K] V) ≃ₗ[R] R,
      (∀ r z, c (r ⊗ₜ[K] z) = r * algebraMap K R (b z)) ∧
      ∀ l : Rˣ, c.symm (l : R) = (l : R) ⊗ₜ[K] v := by
  let c := (LinearEquiv.baseChange K R _ _ b).trans (Algebra.TensorProduct.rid K R R).toLinearEquiv
  have hc : ∀ r z, c (r ⊗ₜ[K] z) = r * algebraMap K R (b z) := by
    intro r z
    simp [c,Algebra.smul_def,mul_comm]
  refine ⟨c,hc,?_⟩
  intro l
  apply c.injective
  rw [LinearEquiv.apply_symm_apply,hc,hb,map_one,mul_one]

#print axioms picIdealRigidRing
#print axioms picIdealRigidBasis
#print axioms picIdealRigidExtend
#print axioms picIdealRigid
end Q484.HeightFull
