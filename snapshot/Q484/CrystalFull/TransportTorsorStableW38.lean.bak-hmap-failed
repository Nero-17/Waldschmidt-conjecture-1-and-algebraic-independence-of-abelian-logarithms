import Q484.SingleCrystal.TransportPowerKill
namespace Q484.Crystal
open Filter
variable {R k : Type*} [CommRing R] [Field k] {p r : ℕ}
set_option maxHeartbeats 3600000

def transportStablePair38 (p r : ℕ) (x y : R) : Prop :=
  (∃ n : ℕ, (x - x^(p^r))^n ∈ Ideal.span {(p:R)}) ∧
  (∃ n : ℕ, (x - y)^n ∈ Ideal.span {(p:R)})

theorem transport_torsor_stableW38 [Fact p.Prime] [CharP k p]
    (ρ : R →+* k) [IsLocalHom ρ] (hq : 1 < p^r)
    (A B : WeierstrassCurve.Affine R) [A.IsElliptic]
    (h₁ : transportStablePair38 p r A.a₁ B.a₁)
    (h₂ : transportStablePair38 p r A.a₂ B.a₂)
    (h₃ : transportStablePair38 p r A.a₃ B.a₃)
    (h₄ : transportStablePair38 p r A.a₄ B.a₄)
    (h₆ : transportStablePair38 p r A.a₆ B.a₆) :
    ∃ W : WeierstrassCurve.Affine R, W.IsElliptic ∧ TraceFrobRelated p r W W ∧
      ∀ᶠ m : ℕ in atTop, TraceFrobRelated p (r*m) A W ∧ TraceFrobRelated p (r*m) B W := by
  have kill (x y : R) (h : ∃ n : ℕ, (x-y)^n ∈ Ideal.span {(p:R)}) :
      ∀ᶠ m : ℕ in atTop, x^(p^(r*m)) - y^(p^(r*m)) ∈ Ideal.span {(p:R)} := by
    obtain ⟨n,hn⟩ := h
    have le : (Ideal.span {x-y})^n ≤ Ideal.span {(p:R)} := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
      exact hn
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Q484.SingleCrystal.transportPowerKill (Fact.out : p.Prime) _ le
      (by rw [pow_mul]; exact hm.trans (Nat.lt_pow_self hq).le)
      (Ideal.subset_span (Set.mem_singleton _))
  have pair (x y : R) (h : transportStablePair38 p r x y) :
      ∀ᶠ m : ℕ in atTop,
        x^(p^(r*m)) - (x^(p^(r*m)))^(p^r) ∈ Ideal.span {(p:R)} ∧
        x^(p^(r*m)) - y^(p^(r*m)) ∈ Ideal.span {(p:R)} := by
    filter_upwards [kill x (x^(p^r)) h.1, kill x y h.2] with m hm hy
    rw [← pow_mul x (p^r) (p^(r*m)), Nat.mul_comm (p^r) (p^(r*m)),
      pow_mul x (p^(r*m)) (p^r)] at hm
    exact ⟨hm,hy⟩
  obtain ⟨n,u,v,w,z,t⟩ := ((pair _ _ h₁).and ((pair _ _ h₂).and
    ((pair _ _ h₃).and ((pair _ _ h₄).and (pair _ _ h₆))))).exists
  let W : WeierstrassCurve.Affine R :=
    ⟨A.a₁^(p^(r*n)), A.a₂^(p^(r*n)), A.a₃^(p^(r*n)), A.a₄^(p^(r*n)), A.a₆^(p^(r*n))⟩
  have hw : TraceFrobRelated p r W W := ⟨u.1,v.1,w.1,z.1,t.1⟩
  have ha : TraceFrobRelated p (r*n) A W := by simp [TraceFrobRelated,W]
  have hb : TraceFrobRelated p (r*n) B W := ⟨u.2,v.2,w.2,z.2,t.2⟩
  refine ⟨W,?_,hw,?_⟩
  · have he : W.map ρ = A.map ((iterateFrobenius k p (r*n)).comp ρ) := by
      ext <;> simp [W,WeierstrassCurve.Affine.map,iterateFrobenius_def]
    constructor
    have hmap : (W.map ρ).Δ = ((iterateFrobenius k p (r*n)).comp ρ) A.Δ := by
      rw [WeierstrassCurve.map_Δ, he, WeierstrassCurve.map_Δ]
    rw [hmap]
    exact A.isUnit_Δ.map _
  · filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨ha,hb⟩
    | succ m _ ih =>
      rw [Nat.mul_succ]
      exact ⟨ih.1.trans hw,ih.2.trans hw⟩

#print axioms transport_torsor_stableW38
end Q484.Crystal
