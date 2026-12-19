import Q484.HeightFull.ChosenPsiChartDouble
import Q484.SignedFull.DirectPsiRowIntegral
import Q484.Local.Factorial

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal MvPolynomial NumberField
open Q484.Division Q484.Local IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2500000

variable {F Base : Type} [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (q : ℕ) [hp : Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place))
local notation "L" => receiveField F q place (Equiv.symm (receivingIndex F place) v)
local notation "σ" => algebraMap F L

theorem psiRowIntegralLocal {V : Type} (bits n b d : ℕ) (hb : 0 < b) (P₀ : MvPolynomial V F)
    (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((b^n*(2*n).factorial^d:ℕ):𝓞 F)}) P₀) (m : V →₀ ℕ) :
    ‖σ (P₀.coeff m)‖ ≤ (2:ℝ)^bits * Real.exp ((Real.log b + 2*d*Real.log q)*n) := by
  let a := 2^bits*(b^n*(2*n).factorial^d)
  have ha : 0 < a := by unfold a; have := Nat.factorial_pos (2*n); positivity
  have hmem : (a:𝓞 F) ∈ Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((b^n*(2*n).factorial^d:ℕ):𝓞 F)} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    unfold a
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨z,hz⟩ := hc m _ hmem
  rw [map_natCast] at hz
  have hi : ‖σ ((a:F)*P₀.coeff m)‖ ≤ 1 := by rw [hz]; exact integral_norm_le_one σ z
  rw [map_mul,norm_mul,map_natCast] at hi
  have hn : 0 < ‖(a:L)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ha.ne')
  refine le_trans ((le_inv_mul_iff₀ hn).mpr hi) ?_
  rw [mul_one]
  have hq := hp.out.pos
  have hf := local_inverse_factorial_le q L (2*n)
  rw [norm_inv] at hf
  have h₂ := psiRowNat (K := L) hp.out (receive_norm_cast F q place _) 2 (by decide)
  have h₀ := psiRowNat (K := L) hp.out (receive_norm_cast F q place _) b hb
  have he : Real.exp ((Real.log b + 2*d*Real.log q)*n) =
      (b:ℝ)^n * ((q:ℝ)^(2*n))^d := by
    rw [show (Real.log b + 2*d*Real.log q)*n =
      (n:ℝ)*Real.log b + (d:ℝ)*(((2*n:ℕ):ℝ)*Real.log q) by push_cast; ring,
      Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
      Real.exp_log (Nat.cast_pos.mpr hb),Real.exp_log (Nat.cast_pos.mpr hq)]
  rw [he]
  unfold a
  simp only [Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,mul_inv,← inv_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₂ bits)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ n)
      (pow_le_pow_left₀ (by positivity) hf d) (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem psiChartSeries_recv {I J : Type} {K : PsiAxis I → Type}
    (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
    (e : Sigma K ≃ J) {b d bits : ℕ} (hb : 0 < b) (hg : IsIntegral ℤ ((b:F)*(g₂/2)))
    (hd : 2 ≤ d) (hu : psiDoubleClear (integralClosure ℤ F).toSubring b d u)
    (h0 : PowerSeries.constantCoeff u = 1)
    {p : MvPolynomial (Unit × P K) F} (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) p)
    (n : ℕ) (t : MarkParam I J →₀ ℕ) (m : ChosenGenerator I J →₀ ℕ) :
    ‖σ ((chosenTotalCoeff (psiChartSeries g₂ n₀ row col u e p) n t).coeff m)‖ ≤
      (2:ℝ)^bits * Real.exp ((Real.log b + 2*d*Real.log q)*n) :=
  psiRowIntegralLocal q place v bits n b d hb _
    (psiChartSeries_double g₂ n₀ row col u e hg hd hu h0 hc le_rfl t) m

#print axioms psiChartSeries_recv
end Q484.Signed.Direct
