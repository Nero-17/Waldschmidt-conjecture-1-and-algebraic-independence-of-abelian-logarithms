import Q484.Crystal.TraceTransportRelated

namespace Q484.SingleCrystal
open Q484.Crystal

variable {A R : Type*} [CommRing A] [CommRing R] {p r e n : ℕ}

theorem transportPowerKill (hp : p.Prime) (I : Ideal R)
    (he : I ^ e ≤ Ideal.span {(p : R)}) (hn : e ≤ p ^ n)
    {x y : R} (h : x-y ∈ I) :
    x^(p^n) - y^(p^n) ∈ Ideal.span {(p:R)} := by
  let J := Ideal.span {(p:R)}
  let π := Ideal.Quotient.mk J
  apply Ideal.Quotient.eq.mp
  change π _ = π _
  rcases subsingleton_or_nontrivial (R ⧸ J) with hs | hnt
  · exact Subsingleton.elim _ _
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP (R ⧸ J) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hz : π ((x-y)^e) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (he (Ideal.pow_mem_pow h e))
  rw [map_pow] at hz
  have hk := pow_eq_zero_of_le hn hz
  rw [map_sub, ← iterateFrobenius_def, map_sub, sub_eq_zero] at hk
  rw [map_pow,map_pow]
  exact hk

theorem transportPowerKillHom (hp : p.Prime) (I : Ideal R)
    (he : I ^ e ≤ Ideal.span {(p:R)}) (hn : e ≤ p^(r*n))
    (f g : A →+* R)
    (h : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp g) :
    ∀ a, (Ideal.Quotient.mk (Ideal.span {(p:R)})) (f a) ^ (p^r)^n =
      (Ideal.Quotient.mk (Ideal.span {(p:R)})) (g a) ^ (p^r)^n := by
  intro a
  rw [← pow_mul, ← map_pow, ← map_pow]
  exact Ideal.Quotient.eq.mpr (transportPowerKill hp I he hn
    (Ideal.Quotient.eq.mp (DFunLike.congr_fun h a)))

theorem transportPowerKillFraction (hp : p.Prime) (I : Ideal R)
    (he : I ^ e ≤ Ideal.span {(p:R)}) (hn : e ≤ p^(r*n))
    {u v x y : R} (h : u*y-x*v ∈ I) :
    u^((p^r)^n)*y^((p^r)^n) - x^((p^r)^n)*v^((p^r)^n) ∈ Ideal.span {(p:R)} := by
  rw [← mul_pow, ← mul_pow, ← pow_mul]
  exact transportPowerKill hp I he hn h

#print axioms transportPowerKill
#print axioms transportPowerKillHom
#print axioms transportPowerKillFraction
end Q484.SingleCrystal
