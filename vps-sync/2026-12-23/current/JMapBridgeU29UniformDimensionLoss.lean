import U29UniformRhoDecay
import Q484.Unnumbered20.WidePath
import Q484.Spectral.StationDiameter
import Q484.Spectral.OrdinaryEnvelope
import Q484.Spectral.Sites
import Q484.Upper.PhysicalCard

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Scales Q484.Upper Filter Real
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem dimensionLogCap (n e : ℕ) (h : n ≤ 2^e) :
    log n / log 2 ≤ (e:ℝ) := by
  rw [Real.log_div_log]
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,Real.logb_zero]
    exact Nat.cast_nonneg _
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hc : (n:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast h
  have hb : (1:ℝ) < 2 := by norm_num
  have hx := Real.logb_le_logb_of_le hb hp hc
  rwa [Real.logb_pow,Real.logb_self_eq_one hb,mul_one] at hx

private theorem stationDimensionFive {s d stage : ℕ} (hs : 0 < s)
    (hsize : s ≤ stage) (hd : d ≤ 2^stage) (hu : 40 ≤ (stage:ℝ)) :
    siteDiameter (chainPosition s (stage:ℝ)) *
      (log (Fintype.card ((j : ChainSites s) → siteBasis s d (stage^100) j)) / log 2) ≤
        5*(stage:ℝ)^101 := by
  have card : Fintype.card ((j : ChainSites s) → siteBasis s d (stage^100) j) =
      Fintype.card (ChainEntries s d (stage^100)) :=
    Fintype.card_congr (groupLegs s d (stage^100)).symm
  unfold siteDiameter
  rw [stationDiameter hs hu (by exact_mod_cast hsize), one_mul, card]
  refine (dimensionLogCap _ _ (physicalChainCard (stage^100) hsize hd)).trans_eq ?_
  push_cast
  rw [show (101:ℕ) = 1+100 by decide, pow_add, pow_one, mul_assoc]

/- U29_weight, lines 5110–5124 and 5231–5235, at the dimension and
   strict-gap arguments of the U29_actual chain application. Instantiate
   paper, hk, ha from the original m,D,k,a scale and i from its tail.
   Supply s,d and their bounds from that chain, with its own stage and t.
   Replace ε by the actual relative residual of Y,Z,G and discharge he,hε
   from the original two error bounds. Replace K by the actual overhead
   constant and discharge hK there. The physical weight and tree witnesses
   from U29_z and U29_tree still have to be joined at that call. -/
theorem u29UniformDimensionLoss {m D : ℕ → ℕ} (paper : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ i in atTop,
      let stage := auxU k (m i)
      let U := (stage : ℝ)
      let t := stage^100
      let q := upperQ a (m i) (D i)
      let γ := (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2
      ∀ s d : ℕ, 0 < s → s ≤ stage → 0 < d → d ≤ 2^stage → 40 ≤ U →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ (2:ℝ)^(-(U^350)) →
        let ρ := u29UpperRho (m i) q ε
        let loss := siteDiameter (chainPosition s U) *
          (log (Fintype.card ((j : ChainSites s) → siteBasis s d t j)) / log 2)
        loss ≤ 5 * U^101 ∧ ρ * loss ≤ 5 / U ∧
        ∀ K : ℝ, K ≤ U^3 → max K 10 * U + 3 * max K 10 < (t:ℝ) * γ / 2 := by
  filter_upwards [u29UniformRhoDecay paper hk ha] with i decay
  intro stage U t q γ s d hs hsize _hd hdU hu ε he hε ρ loss
  have dim : loss ≤ 5 * U^101 := stationDimensionFive hs hsize hdU hu
  obtain ⟨hρ,_,_,small⟩ := decay.2 ε he hε
  refine ⟨dim, ?_, ?_⟩
  · calc
      ρ * loss ≤ ρ * (5 * U^101) := mul_le_mul_of_nonneg_left dim hρ
      _ = 5 * (ρ * U^101) := mul_left_comm _ _ _
      _ ≤ 5 * U⁻¹ := mul_le_mul_of_nonneg_left small (by norm_num)
      _ = 5 / U := (div_eq_mul_inv _ _).symm
  intro K hK
  have h10 : 10 ≤ U^3 := by
    exact (by norm_num : (10:ℝ) ≤ 40^3).trans (pow_le_pow_left₀ (by norm_num) hu 3)
  have ht : U^100 ≤ (t:ℝ) := by
    unfold U t
    rw [Nat.cast_pow] <;> exact le_rfl
  exact wide_path_gap (by linarith only [hu]) (max_le hK h10) ht rfl

#print axioms u29UniformDimensionLoss
end Q484.Unnumbered20
