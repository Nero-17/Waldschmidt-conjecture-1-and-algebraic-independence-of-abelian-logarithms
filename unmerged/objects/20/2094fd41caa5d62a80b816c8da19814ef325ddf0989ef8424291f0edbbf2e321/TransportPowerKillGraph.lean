import Q484.SingleCrystal.TransportPowerKillPoly

namespace Q484.SingleCrystal
open Q484.Crystal Filter MvPolynomial

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {ι σ : Type*} [Finite ι] {p r : ℕ}

theorem transportPowerKillCommute (hp : p.Prime) (hq : 1 < p^r)
    (P : ι → MvPolynomial σ (traceTransportBall K))
    (h : ∀ i j, ‖((P i).coeff j : K) ^ (p^r) - ((P i).coeff j : K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type*} [CommRing S] [CharP S p]
      (f : traceTransportBall K →+* S) (a : σ → S) (i : ι),
      (eval₂ f a (P i))^((p^r)^(n+1)) =
      (eval₂ f (fun j => a j^(p^r)) (P i))^((p^r)^n) := by
  classical
  let T := Σ i : ι, ↥(P i).support
  have ht := transportPowerKillFinite (ι := T) hp hq
    (fun t => (P t.1).coeff t.2.val ^ (p^r)) (fun t => (P t.1).coeff t.2.val)
    (fun t => by simpa only [Subring.coe_pow] using h t.1 t.2.val)
  filter_upwards [ht] with n hn S _ _ f a i
  letI : Fact p.Prime := ⟨hp⟩
  let g := (iterateFrobenius S p (r*(n+1))).comp f
  let g' := (iterateFrobenius S p (r*n)).comp f
  let b := fun j => a j^((p^r)^(n+1))
  have eq : MvPolynomial.map g (P i) = MvPolynomial.map g' (P i) := by
    ext j
    rw [coeff_map,coeff_map]
    by_cases hj : j ∈ (P i).support
    · obtain ⟨c,hc⟩ := Ideal.mem_span_singleton.mp (hn ⟨i,j,hj⟩)
      have e := congrArg f hc
      simp only [map_sub,map_pow,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,sub_eq_zero] at e
      simp only [g,g',RingHom.comp_apply,iterateFrobenius_def,pow_mul]
      rw [pow_succ',pow_mul]
      exact e
    · rw [notMem_support_iff.mp hj,map_zero,map_zero]
  have e := congrArg (eval b) eq
  rw [eval_map,eval_map] at e
  have c₁ : eval₂Hom g b = (iterateFrobenius S p (r*(n+1))).comp (eval₂Hom f a) := by
    ext <;> simp [g,b,iterateFrobenius_def,pow_mul]
  have c₂ : eval₂Hom g' b = (iterateFrobenius S p (r*n)).comp
      (eval₂Hom f (fun j => a j^(p^r))) := by
    ext <;> simp [g',b,iterateFrobenius_def,pow_mul,pow_succ']
  change eval₂Hom g b (P i) = eval₂Hom g' b (P i) at e
  rw [c₁,c₂,RingHom.comp_apply,RingHom.comp_apply,iterateFrobenius_def,iterateFrobenius_def,
    pow_mul,pow_mul] at e
  exact e

theorem transportPowerKillGraph (hp : p.Prime) (hq : 1 < p^r)
    (P D : ι → MvPolynomial σ (traceTransportBall K))
    (hu : ∀ i j, ‖((P i).coeff j : K) ^ (p^r) - ((P i).coeff j : K)‖ < 1)
    (hv : ∀ i j, ‖((D i).coeff j : K) ^ (p^r) - ((D i).coeff j : K)‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {S : Type*} [CommRing S] [CharP S p]
      (f : traceTransportBall K →+* S) (a : σ → S) (i : ι) (x y : S),
      x * eval₂ f a (D i) = eval₂ f a (P i) →
      y * eval₂ f (fun j => a j^(p^r)) (D i) = eval₂ f (fun j => a j^(p^r)) (P i) →
      IsUnit (eval₂ f a (D i)) →
      x^((p^r)^(n+1)) = y^((p^r)^n) := by
  filter_upwards [transportPowerKillCommute hp hq P hu, transportPowerKillCommute hp hq D hv]
    with n hP hD S _ _ f a i x y hx hy hd
  apply (hd.pow ((p^r)^(n+1))).mul_right_cancel
  rw [← mul_pow,hx,hP f a i, hD f a i, ← mul_pow,hy]

#print axioms transportPowerKillCommute
#print axioms transportPowerKillGraph
end Q484.SingleCrystal
