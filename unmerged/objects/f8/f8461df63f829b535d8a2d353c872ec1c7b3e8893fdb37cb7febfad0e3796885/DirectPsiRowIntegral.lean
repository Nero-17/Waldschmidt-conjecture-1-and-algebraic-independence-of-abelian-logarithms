import Q484.HeightFull.ChosenTorsionPsiRows
import Q484.HeightFull.ChosenIdealClear
import Q484.SignedFull.DirectFinalJetScalarFraction
import Q484.Division.IntegralNorm

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Division Q484.Local Q484.Mixed NumberField IsDedekindDomain Q484.Upper
open scoped NumberField

theorem psiRowNat {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] {p : ℕ}
    (hp : p.Prime) (hnorm : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) (hn : 0 < n) :
    ‖(n : K)‖⁻¹ ≤ (n : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p : K)⁻¹, by rw [norm_inv,hnorm,inv_inv]; exact h⟩ }
  have hs : ‖(p : K)‖ < 1 := by rw [hnorm]; exact inv_lt_one_of_one_lt₀ h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k,rfl⟩ := hd
      have hk := Nat.pos_of_mul_pos_left hn
      have hl := ih k (by nlinarith [hp.one_lt]) hk
      rw [Nat.cast_mul,Nat.cast_mul,norm_mul,hnorm,mul_inv_rev,inv_inv,mul_comm]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    · rw [coprime_natCast_norm hs (hp.coprime_iff_not_dvd.mpr hd),inv_one]
      exact_mod_cast hn

variable {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (q : ℕ) [hp : Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (v : ↥(receivingPlaces F place))
local notation "σ" => algebraMap F (receiveField F q place (Equiv.symm (receivingIndex F place) v))

theorem psiRowTorsion (N : ℕ) [NeZero N] :
    ‖σ ((12*N^4:ℕ):F)‖⁻¹ ≤ Real.exp (Real.log ((12*N^4:ℕ):ℝ)) := by
  have hn : 0 < 12*N^4 := Nat.mul_pos (by decide) (pow_pos (NeZero.pos N) _)
  rw [map_natCast,Real.exp_log (Nat.cast_pos.mpr hn)]
  exact psiRowNat hp.out (receive_norm_cast F q place _) _ hn

theorem psiRowIntegral {V : Type} (bits cut : ℕ) (P : MvPolynomial V F)
    (hc : gridIdealClear (Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)}) P) (m : V →₀ ℕ) :
    ‖σ (P.coeff m)‖ ≤ Real.exp (Real.log ((2^bits*(24^cut*(2*cut).factorial^3):ℕ):ℝ)) := by
  let d := 2^bits*(24^cut*(2*cut).factorial^3)
  have hd : 0 < d := by unfold d; have ht := Nat.factorial_pos (2*cut); positivity
  have hmem : (d:𝓞 F) ∈ Ideal.span {((2:𝓞 F)^bits)} *
      Ideal.span {((24^cut*(2*cut).factorial^3:ℕ):𝓞 F)} := by
    rw [Ideal.span_singleton_mul_span_singleton]
    unfold d
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a,ha⟩ := hc m _ hmem
  rw [map_natCast] at ha
  have hall : ‖σ ((d:F) * P.coeff m)‖ ≤ 1 := by
    rw [ha]
    exact integral_norm_le_one σ a
  rw [map_mul,norm_mul] at hall
  have hn : 0 < ‖σ (d:F)‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff _ (σ).injective).mpr (Nat.cast_ne_zero.mpr hd.ne'))
  refine le_trans ((le_inv_mul_iff₀ hn).mpr hall) ?_
  rw [mul_one,map_natCast,Real.exp_log (Nat.cast_pos.mpr hd)]
  exact psiRowNat hp.out (receive_norm_cast F q place _) d hd

#print axioms psiRowIntegral
#print axioms psiRowTorsion
end Q484.Signed.Direct




