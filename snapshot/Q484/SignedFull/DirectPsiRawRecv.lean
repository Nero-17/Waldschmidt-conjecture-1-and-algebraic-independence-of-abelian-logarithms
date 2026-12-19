import Q484.HeightFull.ChosenJetIdealRows
import Q484.HeightFull.PureJetRightReceive
import Q484.Local.DiscLetterGauss

namespace Q484.Signed.Direct
open Q484.Local Q484.CompareFull Q484.Division Q484.Smooth Q484.AddChange
open NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2500000

variable {F I S V Base : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] {d : ℕ}
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem directPsiRawRecv (p : S → MvPolynomial V F)
    (raw : I → V → (Fin d → ℕ) → F) (bad : FinitePlace F → Finset I)
    {bits D J : ℕ} {δ H recvHeight : ℝ}
    (hd : 0 < δ) (hd₁ : δ ≤ 1) (hH : 1 ≤ H)
    (hp : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ D)
    (hr : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ H)
    (hcost : (2:ℝ)^bits * H^D / δ^J ≤ (2:ℝ)^recvHeight) :
    ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val → ∀ k, (∑ j, k j) ≤ J →
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        (letterCoeff (p u) (raw y) k)‖ ≤ (2:ℝ)^recvHeight := by
  intro v u y hy k hk
  let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
  have hcoeff (m) : ‖σ ((p u).coeff m)‖ ≤ (2:ℝ)^bits := by
    have h := naturalClearReceive q σ (D := 2^bits) (by positivity) ((p u).coeff m)
      (by simpa using hp u m)
    simpa using h
  have hb := discLetterGauss σ (fun a b => IsUltrametricDist.norm_add_le_max a b)
    (p u) (raw y) hd.le hH (hr v y hy) hcoeff k
  refine le_trans ?_ hcost
  apply (le_div_iff₀ (pow_pos hd J)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd₁ hk)
    (norm_nonneg _)).trans (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hH (hdeg u)) (by positivity)))

#print axioms directPsiRawRecv
end Q484.Signed.Direct
