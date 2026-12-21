import Q484.Katz.Entry77FixedSeriesGrid
import Q484.CrystalFull.JetHeight
import Q484.Quant.Support
import Q484.Smooth.SimplexMass
namespace Q484.Katz
open Q484.CrystalFull Q484.Smooth MvPolynomial
variable {V U F K : Type} [Fintype V] [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K]
set_option maxHeartbeats 1200000

theorem entry77GridSourceTwo {p : ℕ} (hp : p.Prime) (hπ : ‖(p:K)‖ = (p:ℝ)⁻¹) :
    1 / 2 ≤ ‖(2:K)‖ := by
  by_cases h : p ∣ 2
  · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    subst p
    norm_num at hπ
    rw [hπ]
  · have hlt : ‖(p:K)‖ < 1 := hπ.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
    have hh := entry77GridUnit hp hlt h
    norm_num at hh
    rw [hh]
    norm_num

theorem entry77GridSourcePrice (φ : F →+* K) (ρ : F →+* ℂ) (imag : F) (hi : ρ imag = Complex.I)
    (source : U → MvPolynomial V F) (D bits : ℕ) (H : ℝ)
    (htwo : 1 / 2 ≤ ‖(2:K)‖)
    (hd : ∀ u, (source u).totalDegree ≤ D)
    (hden : ∀ u j, ∃ a b : ℤ, (2:F)^bits * (source u).coeff j = (a:F) + (b:F)*imag)
    (hall : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((source u).coeff j)‖ ≤ Real.exp H) :
    let R₀ := ((D:ℝ)+1)^Fintype.card V * Real.exp H
    0 ≤ R₀ ∧ 0 < (2:ℕ)^bits ∧
    (∀ (ψ : F →+* ℂ) u, simplexMass (MvPolynomial.map ψ (source u)) ≤ R₀) ∧
    0 ≤ (bits:ℝ) ∧
    (∀ u j, j ∈ (source u).support → ‖φ ((source u).coeff j)‖ ≤ (2:ℝ)^(bits:ℝ)) ∧
    (∀ u, (source u).totalDegree ≤ D) ∧
    (∀ u, C ((2^bits:ℕ):F) * source u ∈ jetIntegral _ (integralClosure ℤ F).toSubring) := by
  intro R₀
  have sq : imag^2 = -1 := ρ.injective (by rw [map_pow,hi,Complex.I_sq,map_neg,map_one])
  refine ⟨by unfold R₀; positivity,by positivity,?_,Nat.cast_nonneg _,?_,hd,?_⟩
  · intro ψ u
    have card : ((source u).support.card:ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
      exact_mod_cast Q484.Quant.supportCardBound (source u) (hd u)
    unfold simplexMass
    rw [support_map_of_injective _ ψ.injective]
    simp only [coeff_map]
    refine (Finset.sum_le_sum (fun j _ => hall ψ u j)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (Real.exp_pos _).le
  · intro u j _
    obtain ⟨a,b,eq⟩ := hden u j
    have hs : ‖φ imag‖^2 = 1 := by rw [← norm_pow,← map_pow,sq,map_neg,map_one,norm_neg,norm_one]
    have hI : ‖φ imag‖ ≤ 1 := by nlinarith
    have hh := congrArg φ eq
    rw [map_mul,map_pow,map_ofNat,map_add,map_intCast,map_mul,map_intCast] at hh
    have hh' : ‖(2:K)‖^bits * ‖φ ((source u).coeff j)‖ ≤ 1 := by
      rw [← norm_pow,← norm_mul,hh]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        (IsUltrametricDist.norm_intCast_le_one K a) ?_)
      rw [norm_mul]
      exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K b) (norm_nonneg _) hI
    rw [Real.rpow_natCast]
    have h := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) htwo bits)
      (norm_nonneg _)).trans hh'
    rwa [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one] at h
  · intro u j
    obtain ⟨a,b,eq⟩ := hden u j
    rw [coeff_C_mul,Nat.cast_pow,Nat.cast_ofNat,eq]
    have hI : IsIntegral ℤ imag := by
      apply IsIntegral.of_pow (n:=2) (by decide)
      rw [sq]
      exact isIntegral_one.neg
    let S := (integralClosure ℤ F).toSubring
    have hz (n : ℤ) : (n : F) ∈ S := by
      have hn : n • (1 : F) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem n
      rwa [zsmul_eq_mul,mul_one] at hn
    exact S.add_mem (hz a) (S.mul_mem (hz b) hI)
#print axioms entry77GridSourceTwo
#print axioms entry77GridSourcePrice
end Q484.Katz
