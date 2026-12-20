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
        rw [map_add root,← map_add f]; rfl))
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

theorem rankArchTorusPower {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N) (n : ℕ) (gamma : K)
    (hg : ‖gamma‖ ≤ ((p:ℝ)^2)⁻¹) (χ : G →+ Additive Kˣ) (R Q : G)
    (hQ : N • Q = R) (hR : ((χ R).toMul : K) = exp ((n:K) * gamma))
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    ∃ a : ZMod N,
      ((χ Q).toMul : K) = σ ((root a).val.toMul : F) * exp ((n:K)*(1/N)*gamma) ∧
      ∀ r : ZMod N, ((χ (r.val • Q)).toMul : K) =
        σ ((root (r*a)).val.toMul : F) * exp ((n:K)*((r.val:K)/N)*gamma) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hn,inv_inv]; exact hp1⟩ }
  have hr : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrp : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:K)‖ := by
    rw [hn]
    exact pow_le_of_le_one (by positivity) hr.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have hv : ‖gamma‖ < (p:ℝ)⁻¹ := hg.trans_lt
    ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by rw [pow_two]; exact lt_mul_self hp1))
  let v := exp ((n:K)*(1/N)*gamma)
  have he (k : ℕ) : v^k = exp ((n:K)*((k:K)/N)*gamma) := by
    have h := receiving_power hp.out (hn.trans_lt hr) (by positivity) hrp hv hpN n (k:ℤ)
    rw [Int.cast_natCast,zpow_natCast] at h
    unfold v
    rw [show (n:K)*(1/N)*gamma = (n:K)/N*gamma by ring,h]
    congr 1
    ring
  have hn' : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have eq : v^N = ((χ Q).toMul : K)^N := by
    rw [he,div_self hn',mul_one,← hR,← hQ,map_nsmul]
    rfl
  have nz := (χ Q).toMul.ne_zero
  have nv : v ≠ 0 := fun hz => (pow_ne_zero N nz) (eq.symm.trans (by rw [hz,zero_pow (NeZero.ne N)]))
  obtain ⟨a,ha⟩ := rankArchRootLabel σ root (((χ Q).toMul : K)/v)
    (by rw [div_pow,eq,div_self (pow_ne_zero N nz)])
  have hq := (div_eq_iff nv).mp ha
  refine ⟨a,hq,?_⟩
  intro r
  rw [map_nsmul,← he]
  change ((χ Q).toMul : K)^r.val = _
  rw [hq,mul_pow,show r*a = r.val • a by rw [nsmul_eq_mul,ZMod.natCast_zmod_val],map_nsmul,← map_pow]
  rfl

#print axioms rankArchTorusPower
end Q484.Height
