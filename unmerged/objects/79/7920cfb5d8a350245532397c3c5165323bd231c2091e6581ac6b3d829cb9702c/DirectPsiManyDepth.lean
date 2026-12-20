import Q484.SignedFull.DirectPsiRawTail
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal

theorem psiManyCut (P : ℝ) : seriesCutOrder 1 P = ⌈41*P⌉₊ := by
  simp only [seriesCutOrder,div_one]

theorem psiManyDepth {I J F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (σ : F →+* K) (z : MarkParam I J → K) (c : I → F)
    (gain : ℝ) (hgain : 0 < gain) (hg : gain ≤ 1)
    (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^25)⁻¹)
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^39)⁻¹)
    (hc : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹) :
    1 ≤ 41/gain ∧ (∀ P, seriesCutOrder gain P = ⌈(41/gain)*P⌉₊) ∧
    (∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain)) ∧
    (∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain)) ∧
    (∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(24+15))⁻¹) ∧
    (∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1 : (1:ℝ) ≤ p := by linarith
  have h25 : ((p:ℝ)^25)⁻¹ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-gain) := by
    rw [pow_succ,mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hg).trans
        (by simpa using hp2))
  refine ⟨(le_div_iff₀ hgain).mpr (by linarith),fun _ => rfl,
    fun j => (hz j).trans h25, fun i => (hc i).trans h25,hq,?_⟩
  intro j
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K n)).trans
    ((hz _).trans ?_)
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp1 (by decide))
#print axioms psiManyCut
#print axioms psiManyDepth
end Q484.Signed.Direct

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal
theorem psiManyFixedDepth {I J F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (σ : F →+* K) (z : MarkParam I J → K) (c : I → F)
    (d : ℕ) (hd : 39 ≤ d) (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^d)⁻¹)
    (hc : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹) :
    (∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-(1:ℝ))) ∧
    (∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^24)⁻¹ * (2:ℝ)^(-(1:ℝ))) ∧
    (∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(24+15))⁻¹) ∧
    (∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have h (k : ℕ) (hk : k ≤ d) (j) : ‖z (.inl j)‖ ≤ ((p:ℝ)^k)⁻¹ :=
    (hz j).trans ((inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_right₀ hp1 hk))
  exact (psiManyDepth p n σ z c 1 one_pos le_rfl (h 25 (by omega)) (fun i => h 39 hd _) hc).2.2
#print axioms psiManyFixedDepth
end Q484.Signed.Direct
