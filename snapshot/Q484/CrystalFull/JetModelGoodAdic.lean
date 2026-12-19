import Q484.CrystalFull.JetModelGood
import Q484.Crystal.TraceIdempotentLift

namespace Q484.CrystalFull
open Q484.Crystal
variable {R S K : Type*} [CommRing R] [CommRing S] [IsDomain S] [NormedField K]
    {ℓ q : ℕ} [IsAdicComplete (Ideal.span {(ℓ:S)}) S]

theorem jetModel_unit_reflect (hq : 1 < q)
    (hpow : ∀ x : S, x^q-x ∈ Ideal.span {(ℓ:S)})
    (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (hp : ‖(ℓ:K)‖ < 1)
    (x : S) (hx : ‖f x‖ = 1) : IsUnit x := by
  let I : Ideal S := Ideal.span {(ℓ:S)}
  let π := Ideal.Quotient.mk I
  have hn : π x ≠ 0 := by
    intro hz
    obtain ⟨y,hy⟩ := Ideal.mem_span_singleton.mp
      (show x ∈ Ideal.span {(ℓ:S)} from Ideal.Quotient.eq_zero_iff_mem.mp hz)
    rw [hy,map_mul,map_natCast,norm_mul] at hx
    exact (ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) (hf y)).trans_lt hp)) hx
  obtain ⟨n,he⟩ : ∃ n : ℕ, q = n+1+1 := ⟨q-2,by omega⟩
  have h : π x ^ (n+1) * π x = π x := by
    have h₀ : π (x^q - x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hpow x)
    rw [map_sub,map_pow,he,pow_succ,sub_eq_zero] at h₀
    exact h₀
  have hi : IsIdempotentElem (π x ^ (n+1)) := by
    change π x ^ (n+1) * π x ^ (n+1) = π x ^ (n+1)
    calc
      _ = (π x ^ (n+1) * π x) * π x ^ n := by ring
      _ = _ := by rw [h,pow_succ']
  obtain ⟨a,⟨ha,ea⟩,_⟩ := trace_idempotent_lift I _ hi
  have h₁ : a = 1 := by
    have hz : a*(a-1) = 0 := by rw [mul_sub,ha.eq,mul_one,sub_self]
    rcases mul_eq_zero.mp hz with hzero | hone
    · rw [hzero,map_zero] at ea
      rw [← ea,zero_mul] at h
      exact (hn h.symm).elim
    · exact sub_eq_zero.mp hone
  rw [h₁,map_one,pow_succ'] at ea
  letI := isLocalHom_of_le_jacobson (IsAdicComplete.le_jacobson I)
  apply isUnit_of_map_unit π
  exact isUnit_of_mul_isUnit_left (show IsUnit (π x * π x^n) from ea ▸ isUnit_one)

theorem jetModelFive_good_adic [IsUltrametricDist K]
    (i : R →+* K) (hi : ∀ x, ‖i x‖ ≤ 1) (f : S →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hq : 1 < q) (hpow : ∀ x : S, x^q-x ∈ Ideal.span {(ℓ:S)})
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve S) (c d : Fin 5 → R)
    [((jetModelFive c d).map (Polynomial.evalRingHom 0)).IsElliptic]
    (close : ∀ k, ‖i (c k)-f (jetModelCoeffs L k)‖ < 1) : L.IsElliptic := by
  have hp : ‖(ℓ:K)‖ < 1 := by rw [hπ]; exact div_lt_one (by linarith) |>.mpr hℓ
  exact jetModelFive_good i hi f hf (jetModel_unit_reflect hq hpow f hf hp) L c d close

end Q484.CrystalFull
