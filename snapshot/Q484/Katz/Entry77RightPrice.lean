import Q484.Local.Factorial
import Q484.Division.ReceivePadic
namespace Q484.Katz
open NumberField IsDedekindDomain Q484.Division Q484.Local
open scoped Classical

theorem entry77RightPrice (p : ℕ) [hp : Fact p.Prime] (K : Type)
    [NormedField K] [NormedAlgebra ℚ_[p] K] (a n : ℕ) (ha : ¬ p ∣ a) :
    ‖((a * n.factorial : ℕ) : K)‖⁻¹ ≤ (2:ℝ)^(Real.logb 2 p * n) := by
  have hu : ‖(a : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) a, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr ha)
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  rw [Nat.cast_mul,norm_mul,hu,one_mul,← norm_inv,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hpos]
  exact local_inverse_factorial_le p K n

theorem entry77RightReceive {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    {β G X : Type} [Fintype β] [Fintype G] (k L m : ℕ) (full : Finset X)
    (ha : ¬ p ∣ Fintype.card G) :
    ‖((Fintype.card (Fin k × β → G) * (L + full.card * (m-1)).factorial : ℕ) :
      receiveField F p place v)‖⁻¹ ≤
      (2:ℝ)^(Real.logb 2 p * ((L + full.card * (m-1) : ℕ) : ℝ)) := by
  apply entry77RightPrice p
  rw [Fintype.card_fun]
  exact fun h => ha (hp.out.dvd_of_dvd_pow h)

#print axioms entry77RightReceive
end Q484.Katz
