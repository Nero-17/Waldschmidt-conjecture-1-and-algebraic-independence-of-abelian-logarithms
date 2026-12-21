import Q484.Height.VectorTorsion
import Q484.Readout.ShiftStandard
namespace Q484.Height
open Q484.Readout
set_option maxHeartbeats 1200000
theorem markedRootUnit {F : Type} [Field F] {N : ℕ} [NeZero N] (σ : F →+* ℂ)
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1) :
    ∃ (r : Fˣ) (root : ZMod N ≃+ killedBy N (Additive Fˣ)),
      (r : F) = ζ ∧ IsPrimitiveRoot r N ∧ (root 1).val.toMul = r ∧
      σ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / N) := by
  have hn := NeZero.ne N
  have hp := Complex.isPrimitiveRoot_exp N hn
  have he : σ ζ = Complex.exp (2 * Real.pi * Complex.I / N) := by
    rw [hζ, ← shiftStandard]
    by_cases h : N = 1
    · subst N
      have ht := hp.pow_eq_one
      rw [pow_one] at ht
      rw [ht,one_pow]
    · haveI : Fact (1 < N) := ⟨by omega⟩
      rw [ZMod.val_one, pow_one]
  have hz : ζ ≠ 0 := by
    intro h
    rw [h,zero_pow hn] at hroot
    exact zero_ne_one hroot
  let r := Units.mk0 ζ hz
  have hr : r ^ N = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hroot)
  have prim : IsPrimitiveRoot r N := by
    refine ⟨hr,fun m hm => hp.dvd_of_pow_eq_one m ?_⟩
    rw [← he,← map_pow]
    have hh : ζ ^ m = 1 := by
      change (r : F)^m = 1
      rw [← Units.val_pow_eq_pow_val,hm]
      rfl
    rw [hh,map_one]
  have pow (m : ℕ) : r ^ (m % N) = r ^ m := by
    conv => rhs; rw [← Nat.mod_add_div m N,pow_add,pow_mul,hr,one_pow,mul_one]
  let f : ZMod N →+ killedBy N (Additive Fˣ) :=
    { toFun := fun a => ⟨Additive.ofMul (r ^ a.val),by
        change (r ^ a.val) ^ N = 1
        rw [← pow_mul,Nat.mul_comm,pow_mul,hr,one_pow]⟩
      map_zero' := by
        apply Subtype.ext
        change Additive.ofMul (r ^ (0:ZMod N).val) = Additive.ofMul 1
        rw [ZMod.val_zero,pow_zero]
      map_add' := by
        intro a b
        apply Subtype.ext
        change Additive.ofMul (r ^ (a+b).val) = Additive.ofMul (r ^ a.val * r ^ b.val)
        rw [ZMod.val_add,pow,pow_add] }
  have hf (a : ZMod N) : (f a).val.toMul = r ^ a.val := rfl
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro a ha
    have hd : N ∣ a.val := prim.dvd_of_pow_eq_one _ (by rw [← hf,ha];rfl)
    exact ZMod.val_injective N (by rw [ZMod.val_zero];exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a))
  have hsur : Function.Surjective f := by
    intro x
    have hx : σ (x.val.toMul : F) ^ N = 1 := by
      have hh : x.val.toMul ^ N = 1 := x.property
      rw [← map_pow,← Units.val_pow_eq_pow_val,hh,Units.val_one,map_one]
    obtain ⟨a,_,ha⟩ := hp.eq_pow_of_pow_eq_one hx
    refine ⟨(a : ZMod N),Subtype.ext ?_⟩
    apply Additive.toMul.injective
    rw [hf,ZMod.val_natCast,pow]
    apply Units.ext
    apply σ.injective
    rw [Units.val_pow_eq_pow_val,map_pow]
    change σ ζ ^ a = _
    rw [he]
    exact ha
  let root := AddEquiv.ofBijective f ⟨hinj,hsur⟩
  have h1 : (root 1).val.toMul = r := by
    change (f 1).val.toMul = r
    rw [hf, ← Nat.cast_one (R := ZMod N), ZMod.val_natCast,pow,pow_one]
  exact ⟨r,root,rfl,prim,h1,by rw [h1];exact he⟩
#print axioms markedRootUnit
end Q484.Height
