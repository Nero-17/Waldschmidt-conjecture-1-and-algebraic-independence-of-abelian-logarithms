import Q484.Height.VectorTorsion
import Q484.Mixed.ReceivingPower

namespace Q484.Height
open NormedSpace Q484.Mixed
variable {F G : Type} [Field F] [AddCommGroup G]

section
variable {K : Type} [Field K] {N : ℕ} [NeZero N]
  (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ))

theorem rankArchRootLabel (y : K) (hy : y ^ N = 1) :
    ∃ a : ZMod N, y = σ ((root a).val.toMul : F) := by
  have h : IsPrimitiveRoot ((root 1).val.toMul : F) N := by
    constructor
    · exact congrArg (fun x : Additive Fˣ => (x.toMul : F))
        (show N • (root 1).val = 0 from (root 1).property)
    · intro m hm
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      apply root.injective
      rw [map_zero,show (m : ZMod N) = m • (1 : ZMod N) by rw [nsmul_eq_mul,mul_one],map_nsmul]
      apply Subtype.ext
      apply Additive.toMul.injective
      apply Units.ext
      exact hm
  obtain ⟨k,_,hk⟩ := (h.map_of_injective σ.injective).eq_pow_of_pow_eq_one hy
  refine ⟨(k : ZMod N),?_⟩
  rw [show (k : ZMod N) = k • (1 : ZMod N) by rw [nsmul_eq_mul,mul_one],map_nsmul]
  change y = σ (((root 1).val.toMul : F) ^ k)
  rw [map_pow]
  exact hk.symm

theorem rankArchRootChange :
    ∃ e : ZMod N ≃+ killedBy N (Additive Kˣ),
      ∀ a, ((e a).val.toMul : K) = σ ((root a).val.toMul : F) := by
  let f : Additive Fˣ →+ Additive Kˣ :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (Units.map σ.toMonoidHom a.toMul))
      (fun _ _ => Additive.toMul.injective (map_mul (Units.map σ.toMonoidHom) _ _))
  let g : ZMod N →+ killedBy N (Additive Kˣ) :=
    AddMonoidHom.mk' (fun a => ⟨f (root a).val,by
      change N • f (root a).val = 0
      rw [← map_nsmul,show N • (root a).val = 0 from (root a).property,map_zero]⟩)
      (fun a b => Subtype.ext (by
        change f (root (a+b)).val = f (root a).val + f (root b).val
        rw [map_add,← map_add]; rfl))
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      apply root.injective
      apply Subtype.ext
      apply Additive.toMul.injective
      apply Units.ext
      apply σ.injective
      exact congrArg (fun x : killedBy N (Additive Kˣ) => (x.val.toMul : K)) h
    · intro y
      obtain ⟨a,ha⟩ := rankArchRootLabel σ root (y.val.toMul : K)
        (congrArg (fun x : Additive Kˣ => (x.toMul : K)) (show N • y.val = 0 from y.property))
      exact ⟨a,Subtype.ext (Additive.toMul.injective (Units.ext ha.symm))⟩
  exact ⟨AddEquiv.ofBijective g hg,fun _ => rfl⟩

theorem rankArchTorusLabel (χ : G →+ Additive Kˣ) (D : G) (hd : N • D = 0) :
    ∃ a : ZMod N, ((χ D).toMul : K) = σ ((root a).val.toMul : F) := by
  apply rankArchRootLabel
  exact congrArg (fun x : Additive Kˣ => (x.toMul : K))
    (show N • χ D = 0 by rw [← map_nsmul,hd,map_zero])
end

#print axioms rankArchRootChange
end Q484.Height
