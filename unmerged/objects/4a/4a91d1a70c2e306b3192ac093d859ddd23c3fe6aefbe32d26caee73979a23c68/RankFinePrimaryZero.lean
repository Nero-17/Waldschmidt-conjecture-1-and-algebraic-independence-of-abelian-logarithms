import Q484.HeightFull.RankFineLimit
import Q484.HeightFull.TorsionLevel

namespace Q484.Height
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T]

theorem rankFinePrimaryLevel (n : ℕ) (t : T)
    (ht : (1 : ℤ_[p]) ⊗ₜ[ℤ] t = 0) : ∃ y : T, p^n • y = t := by
  letI : Module (ZMod (p^n)) (T ⧸ rankFineLevel p T n) :=
    QuotientAddGroup.zmodModule fun x => ⟨x,rfl⟩
  letI : Module ℤ_[p] (T ⧸ rankFineLevel p T n) :=
    Module.compHom _ (PadicInt.toZModPow n)
  let q := QuotientAddGroup.mk' (rankFineLevel p T n)
  let bil : ℤ_[p] →ₗ[ℤ] T →ₗ[ℤ] (T ⧸ rankFineLevel p T n) :=
    LinearMap.mk₂ ℤ (fun a x => a • q x)
      (fun a b x => add_smul a b (q x))
      (fun r a x => by rw [smul_assoc])
      (fun a x y => by rw [map_add,smul_add])
      (fun r a x => by rw [map_zsmul,smul_comm])
  have h := congrArg (TensorProduct.lift bil) ht
  rw [TensorProduct.lift.tmul, map_zero] at h
  change (1 : ℤ_[p]) • q t = 0 at h
  rw [one_smul] at h
  change (QuotientAddGroup.mk t : T ⧸ rankFineLevel p T n) = 0 at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  exact h

theorem rankFinePrimaryZero [Finite T] (t : T) (ht : ∃ b : ℕ, p^b • t = 0)
    (hz : (1 : ℤ_[p]) ⊗ₜ[ℤ] t = 0) : t = 0 := by
  have hf : (⊥ : AddSubgroup T).index ≠ 0 := by
    rw [AddSubgroup.index_bot]
    exact Nat.card_pos.ne'
  have hc : Set.InjOn (0 : T →+ ℚ_[p]) (⊥ : AddSubgroup T) := by
    intro x hx y hy _
    exact (show x = 0 from hx).trans (show y = 0 from hy).symm
  obtain ⟨a,ha⟩ := torsion_detected_at_level ⊥ hf (0 : T →+ ℚ_[p]) hc
  obtain ⟨b,hb⟩ := ht
  exact ha t b hb (rankFinePrimaryLevel p T a t hz)

#print axioms rankFinePrimaryZero
end Q484.Height


namespace Q484.Height
open scoped TensorProduct
variable (p : ℕ) [Fact p.Prime] (T : Type) [AddCommGroup T] [Finite T]

theorem rankFinePrimaryLift
    (rep : ∀ x : ℤ_[p] ⊗[ℤ] T, ∃ t : T, (∃ b : ℕ, p^b • t = 0) ∧ (1 : ℤ_[p]) ⊗ₜ[ℤ] t = x) :
    ∃ j : (ℤ_[p] ⊗[ℤ] T) →+ T, Function.Injective j ∧
      (∀ z, ∃ b : ℕ, p^b • j z = 0) ∧ (∀ z, (1 : ℤ_[p]) ⊗ₜ[ℤ] j z = z) ∧
      (∀ t, (∃ b : ℕ, p^b • t = 0) → j (1 ⊗ₜ[ℤ] t) = t) := by
  choose j hj he using rep
  have eq (t u : T) (ht : ∃ b : ℕ, p^b • t = 0) (hu : ∃ b : ℕ, p^b • u = 0)
      (h : (1 : ℤ_[p]) ⊗ₜ[ℤ] t = (1 : ℤ_[p]) ⊗ₜ[ℤ] u) : t = u := by
    obtain ⟨a,ha⟩ := ht
    obtain ⟨b,hb⟩ := hu
    apply sub_eq_zero.mp
    refine rankFinePrimaryZero p T _ ⟨a+b, ?_⟩ ?_
    · rw [smul_sub,pow_add,mul_smul, mul_smul, hb, smul_zero, ← mul_smul, mul_comm, mul_smul, ha, smul_zero, sub_zero]
    · rw [TensorProduct.tmul_sub,h,sub_self]
  let f : (ℤ_[p] ⊗[ℤ] T) →+ T := {
    toFun := j
    map_zero' := rankFinePrimaryZero p T _ (hj 0) (he 0)
    map_add' := by
      intro x y
      apply eq _ _ (hj _)
      · obtain ⟨a,ha⟩ := hj x
        obtain ⟨b,hb⟩ := hj y
        refine ⟨a+b, ?_⟩
        rw [smul_add,pow_add,mul_smul,mul_smul,hb,smul_zero,← mul_smul,mul_comm,mul_smul,ha,smul_zero,add_zero]
      · rw [TensorProduct.tmul_add,he,he,he] }
  refine ⟨f,?_,hj,he,fun t ht => eq _ _ (hj _) ht (he _)⟩
  intro x y h
  exact (he x).symm.trans ((congrArg (fun t : T => (1 : ℤ_[p]) ⊗ₜ[ℤ] t) h).trans (he y))

#print axioms rankFinePrimaryLift
end Q484.Height

