import Q484.Signed.CMCharacter
import Q484.Signed.CMDescent
import Q484.Rank.Tensor

namespace Q484.Signed
open Q484.Rank
open scoped TensorProduct

theorem character_transport_injective {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (hi : Function.Injective i) (f : B →+ C) [Fintype f.ker] :
    Function.Injective ((f.comp i).toIntLinearMap.baseChange ℚ) := by
  let t := (f.comp i).toIntLinearMap.baseChange ℚ
  apply (injective_iff_map_eq_zero t).mpr
  intro x hx
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz : rationalTensor C (f (i y)) = 0 := by
    change t (rationalTensor A y) = 0
    rw [← hy,map_zsmul,hx,smul_zero]
  obtain ⟨b,hb,hby⟩ := (rationalTensor_eq_zero_iff _).mp hz
  have hm : i (b • y) ∈ f.ker := by
    change f (i (b • y)) = 0
    rw [map_zsmul,map_zsmul,hby]
  have hk : Nat.card f.ker • i (b • y) = 0 := by
    exact congrArg Subtype.val (show Nat.card f.ker • (⟨_,hm⟩ : f.ker) = 0 from
      card_nsmul_eq_zero' _)
  have hzero : rationalTensor A y = 0 := by
    apply (rationalTensor_eq_zero_iff _).mpr
    refine ⟨(Nat.card f.ker : ℤ) * b, mul_ne_zero (Int.ofNat_ne_zero.mpr Nat.card_pos.ne') hb, ?_⟩
    rw [mul_smul,Int.natCast_zsmul]
    apply hi
    rw [map_nsmul,hk,map_zero]
  rw [hzero,← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (Int.cast_ne_zero.mpr ha)

theorem character_transport_union {I L V G : Type*} [Fintype I] [Field L] [Algebra ℚ L]
    [AddCommGroup V] [Module ℚ V] [Module L V] [IsScalarTower ℚ L V]
    [Group G] {ι : I → Type*} [∀ i, Fintype (ι i)]
    (P : ∀ i, ι i → V) (hp : ∀ i, LinearIndependent ℚ (P i))
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a)
    (τ : I → V →+ V) (hτ : ∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x)
    (hP : ∀ i j, τ i (P i j) = P i j)
    (χ : I → G →* L) (hd : Function.Injective χ) (ρ : G → Module.End L V)
    (he : ∀ g i j, ρ g (P i j) = χ i g • P i j) :
    LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) ∧
    LinearIndependent ℚ (fun a : Σ i, ι i => P a.1 a.2) := by
  have h := character_union_independent χ hd ρ P he
    (fun i => cm_fixed_independent σ hinv hfix (τ i) (hτ i) (P i) (hP i) (hp i))
  refine ⟨h, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc a
  apply (algebraMap ℚ L).injective
  rw [map_zero]
  exact Fintype.linearIndependent_iff.mp h (fun j => algebraMap ℚ L (c j))
    (by simpa only [algebraMap_smul] using hc) a

end Q484.Signed
