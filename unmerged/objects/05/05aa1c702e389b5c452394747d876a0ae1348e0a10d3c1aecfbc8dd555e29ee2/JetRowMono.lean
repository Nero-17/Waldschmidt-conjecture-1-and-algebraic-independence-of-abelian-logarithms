import Q484.MixedFull.JetRowCosts

namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {q : ℕ} [Fact q.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]


variable {R : ℝ} {c J : ℕ} {cost recv arch cost' recv' arch' : ℝ}
  {E : Type} {a : S → I → (Fin d → ℕ) → E → F}

theorem jetRowCosts.mono (h : jetRowCosts q place J a R c cost recv arch)
    (hc : cost ≤ cost') (hr : recv ≤ recv') (ha : arch ≤ arch') :
    jetRowCosts q place J a R c cost' recv' arch' := by
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha',hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := h
  exact ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha',hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost.trans hc,
    hrecv.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    harch.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)⟩

theorem jetRowCosts.raiseExponent {m u v : ℕ}
    (h : jetRowCosts q place J a R c ((m:ℝ)*R^u*Real.log 2) recv ((m:ℝ)*R^u))
    (hR : 1 ≤ R) (hu : u ≤ v) (hr : recv ≤ recv') :
    jetRowCosts q place J a R c ((m:ℝ)*R^v*Real.log 2) recv' ((m:ℝ)*R^v) := by
  have hmv := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hu) (Nat.cast_nonneg (α := ℝ) m)
  exact h.mono (mul_le_mul_of_nonneg_right hmv (Real.log_nonneg (by norm_num))) hr hmv

#print axioms jetRowCosts.raiseExponent
end Q484.Mixed
