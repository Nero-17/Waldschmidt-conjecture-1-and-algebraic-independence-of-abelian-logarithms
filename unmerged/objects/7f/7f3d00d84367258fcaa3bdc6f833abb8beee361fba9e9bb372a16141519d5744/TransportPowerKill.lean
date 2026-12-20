import Q484.Crystal.TraceTransportRelated
import Q484.Crystal.TraceTransportRamified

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
  rw [← pow_mul, ← map_pow _ (f a), ← map_pow _ (g a)]
  exact Ideal.Quotient.eq.mpr (transportPowerKill hp I he hn
    (Ideal.Quotient.eq.mp (DFunLike.congr_fun h a)))

theorem transportPowerKillFraction (hp : p.Prime) (I : Ideal R)
    (he : I ^ e ≤ Ideal.span {(p:R)}) (hn : e ≤ p^(r*n))
    {u v x y : R} (h : u*y-x*v ∈ I) :
    u^((p^r)^n)*y^((p^r)^n) - x^((p^r)^n)*v^((p^r)^n) ∈ Ideal.span {(p:R)} := by
  rw [← mul_pow, ← mul_pow, ← pow_mul]
  exact transportPowerKill hp I he hn h

open Filter
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {ι : Type*}

theorem transportPowerKillBall (hp : p.Prime) (hq : 1 < p^r)
    (x y : traceTransportBall K) (h : ‖(x:K)-(y:K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, x^((p^r)^n) - y^((p^r)^n) ∈
      Ideal.span {(p:traceTransportBall K)} := by
  have pos : 0 < ‖(p : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).eventually
    (gt_mem_nhds pos)
  obtain ⟨e,he⟩ := eventually_atTop.1 small
  have hd : (x-y)^e ∈ Ideal.span {(p:traceTransportBall K)} := by
    apply Ideal.mem_span_singleton.mpr
    have hdiv : ((x:K)-(y:K))^e / (p:K) ∈ traceTransportBall K := by
      change ‖((x:K)-(y:K))^e / (p:K)‖ ≤ 1
      rw [norm_div,div_le_one pos,norm_pow]
      exact (he e le_rfl).le
    refine ⟨⟨_,hdiv⟩,?_⟩
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_natCast]
    change ((x:K)-(y:K))^e = (p:K)*(((x:K)-(y:K))^e / (p:K))
    rw [mul_comm,div_mul_cancel₀ _ (norm_pos_iff.mp pos)]
  have hle : (Ideal.span {x-y})^e ≤ Ideal.span {(p:traceTransportBall K)} := by
    rw [Ideal.span_singleton_pow,Ideal.span_singleton_le_iff_mem]
    exact hd
  filter_upwards [eventually_ge_atTop e] with n hn
  rw [← pow_mul]
  exact transportPowerKill hp _ hle (by rw [pow_mul]; exact hn.trans (Nat.lt_pow_self hq).le)
    (Ideal.subset_span (Set.mem_singleton _))

theorem transportPowerKillFinite [Finite ι] (hp : p.Prime) (hq : 1 < p^r)
    (x y : ι → traceTransportBall K) (h : ∀ i, ‖(x i:K)-(y i:K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i, x i^((p^r)^n) - y i^((p^r)^n) ∈
      Ideal.span {(p:traceTransportBall K)} :=
  eventually_all.mpr fun i => transportPowerKillBall hp hq (x i) (y i) (h i)

#print axioms transportPowerKillBall
#print axioms transportPowerKillFinite
#print axioms transportPowerKill
#print axioms transportPowerKillHom
#print axioms transportPowerKillFraction
end Q484.SingleCrystal
