import Q484.SingleCrystal.TransportPowerKill

namespace Q484.SingleCrystal
open Q484.Crystal Filter MvPolynomial

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
  {ι σ : Type*} {p r : ℕ}

theorem transportPowerKillRational [Finite ι] (hp : p.Prime) (hq : 1 < p^r)
    (u v x y : ι → traceTransportBall K)
    (h : ∀ i, ‖(u i:K)*(y i:K)-(x i:K)*(v i:K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ i, u i^((p^r)^n)*y i^((p^r)^n) -
      x i^((p^r)^n)*v i^((p^r)^n) ∈ Ideal.span {(p:traceTransportBall K)} := by
  filter_upwards [transportPowerKillFinite hp hq (fun i => u i*y i) (fun i => x i*v i) h]
    with n hn i
  simpa only [mul_pow] using hn i

theorem transportPowerKillPoly [Finite ι] (hp : p.Prime) (hq : 1 < p^r)
    (u v : ι → MvPolynomial σ (traceTransportBall K))
    (h : ∀ i j, ‖((u i).coeff j : K) - ((v i).coeff j : K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type*} [CommRing S] [CharP S p]
      (f : traceTransportBall K →+* S) (a : σ → S) (i : ι),
      (eval₂ f a (u i))^((p^r)^n) = (eval₂ f a (v i))^((p^r)^n) := by
  classical
  let T := Σ i : ι, ↥((u i).support ∪ (v i).support)
  have ht := transportPowerKillFinite (ι := T) hp hq
    (fun t => (u t.1).coeff t.2.val) (fun t => (v t.1).coeff t.2.val)
    (fun t => h t.1 t.2.val)
  filter_upwards [ht] with n hn S _ _ f a i
  letI : Fact p.Prime := ⟨hp⟩
  let g := (iterateFrobenius S p (r*n)).comp f
  have eq : MvPolynomial.map g (u i) = MvPolynomial.map g (v i) := by
    ext j
    rw [coeff_map,coeff_map]
    by_cases hj : j ∈ (u i).support ∪ (v i).support
    · obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hn ⟨i,j,hj⟩)
      have e := congrArg f hc
      simp only [map_sub,map_pow,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,sub_eq_zero] at e
      simpa only [g,RingHom.comp_apply,iterateFrobenius_def,pow_mul] using e
    · simp only [Finset.mem_union,not_or,mem_support_iff,not_not] at hj
      rw [hj.1,hj.2]
  have e := congrArg (eval (fun j => iterateFrobenius S p (r*n) (a j))) eq
  rw [eval_map,eval_map] at e
  have compat (P : MvPolynomial σ (traceTransportBall K)) :
      eval₂ g (fun j => iterateFrobenius S p (r*n) (a j)) P =
        iterateFrobenius S p (r*n) (eval₂ f a P) := by
    change (eval₂Hom g (fun j => iterateFrobenius S p (r*n) (a j))) P =
      ((iterateFrobenius S p (r*n)).comp (eval₂Hom f a)) P
    apply DFunLike.congr_fun
    ext <;> simp [g]
  rw [compat,compat,iterateFrobenius_def,iterateFrobenius_def,pow_mul] at e
  exact e

#print axioms transportPowerKillRational
#print axioms transportPowerKillPoly
end Q484.SingleCrystal
