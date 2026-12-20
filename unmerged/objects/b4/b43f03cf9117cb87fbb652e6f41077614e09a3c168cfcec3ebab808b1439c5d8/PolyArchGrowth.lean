import Q484.QuantFull.PolyBitsGrowth
namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Filter
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem polyArchGrowth (d t J cut D₁ m N : ℕ) (X S aa B : ℝ)
    (hx : 1 ≤ X) (hs : 1 ≤ S) (hl : Real.log X ≤ S^2)
    (hJ : (J:ℝ)+1 ≤ X) (hcut : (cut:ℝ)+2 ≤ X) (hD : (D₁:ℝ)+1 ≤ X)
    (ht : (t:ℝ) ≤ X) (hd : (d:ℝ) ≤ X) (hm : (m:ℝ) ≤ X)
    (hN : 0 < N) (hn : Real.log (N:ℝ) ≤ S)
    (hb : B ≤ X) (haa : 0 ≤ aa) (ha : aa ≤ 50*(X*S^2))
    (ht' : Real.log (2*((1:ℝ)+1)^t) ≤ S) :
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^t * ((((cut : ℝ)+1)^t * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          ((2:ℝ)^t * max 1 B)^J))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) * ((cut : ℝ) + 1) ^ t) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ t)) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) * ((cut : ℝ) + 1) ^ t))
    let loss := Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) * ((D₁ : ℝ) + 1) ^ t)
    let size₀ := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^t * ((2:ℝ)^aa*(max 1 (m:ℝ))^J))
    let size := (Fintype.card (JetIndex d (J+1)) : ℝ) * (((D₁ : ℝ)+1)^t * (size₀*bound))
    H₂ ≤ 20*(X*S^2) ∧ loss ≤ 3*(X*S^2) ∧ polyGridBits size ≤ 150*(X*S^2) ∧
      Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m:ℝ)) ≤ 2*(X*S^2) := by
  intro bound H₂ loss size₀ size
  have hS : S ≤ S^2 := by nlinarith
  have hj : (J:ℝ) ≤ X := by linarith
  have hc : (cut:ℝ) ≤ X := by linarith
  have h₀ : 0 < (Fintype.card (JetIndex d (J+1)):ℝ) := by
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨fun _ => 0,by simp [jetDegree]⟩⟩)
  have h₁ := polyLogCard hx hs hl hd hJ (coordinate_jet_bound d (J+1))
  have h₂ := (Real.log_le_log h₀ (le_add_of_nonneg_right zero_le_one)).trans h₁
  have h₃ := polyLogPow hx hs hl ht (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have h₄ := polyLogPow hx hs hl ht (le_add_of_nonneg_left (Nat.cast_nonneg cut))
    (by linarith : (cut:ℝ)+1 ≤ X)
  have h₅ := polyLogPow hx hs hl hj (le_max_left 1 (m:ℝ)) (max_le hx hm)
  have h₆ := polyLogPow hx hs hl hj (le_max_left 1 B) (max_le hx hb)
  have h₇ := polyLogPow hx hs hl hc (le_max_left 1 B) (max_le hx hb)
  have h₈ := polyFactBound hx hl hj
  have h₉ := polyFactBound hx hl hc
  have hX : S^2 ≤ X*S^2 := le_mul_of_one_le_left (sq_nonneg _) hx
  have hlog {x : ℝ} (hp : 0 < x) (hu : x ≤ X) := ((Real.log_le_log hp hu).trans hl).trans hX
  have h₁₀ := hlog (by positivity) (by linarith : (cut:ℝ)+1 ≤ X)
  have h₁₁ := hlog (by positivity) (by linarith : (cut:ℝ)+1+1 ≤ X)
  have h₁₂ := mul_le_mul hc (hn.trans hS) (Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))) (by positivity)
  have h₁₃ : (J:ℝ)*Real.log (2*((1:ℝ)+1)^t) ≤ X*S^2 :=
    (mul_le_mul_of_nonneg_left (ht'.trans hS) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hj (sq_nonneg _))
  have h₁₄ : (J:ℝ)*Real.log ((2:ℝ)^t) ≤ X*S^2 := by
    have hu : Real.log ((2:ℝ)^t) ≤ Real.log (2*((1:ℝ)+1)^t) := by
      rw [show (1:ℝ)+1=2 by norm_num]
      exact Real.log_le_log (by positivity) (by linarith [show 0 < (2:ℝ)^t by positivity])
    exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₁₃
  have ht0 : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  have hm0 : 0 < max 1 (m:ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  rw [Real.log_pow] at h₅ h₆ h₇
  have hy : 0 ≤ X*S^2 := by positivity
  refine ⟨?_,?_,?_,by linarith only [h₅,h₈]⟩
  · unfold H₂
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Fintype.card_fin,Nat.cast_add,Nat.cast_one,
      Real.log_mul (by positivity : (cut:ℝ)+1+1 ≠ 0) (by positivity),
      Real.log_mul (by positivity : (Fintype.card (JetIndex d (J+1)):ℝ)+1 ≠ 0) (by positivity)]
    linarith only [hy,h₁,h₄,h₆,h₇,h₈,h₉,h₁₁,h₁₂,h₁₃]
  · unfold loss
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith only [h₁,h₃]
  · have hb' : Real.log bound ≤ 8*(X*S^2) := by
      unfold bound
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
        Real.log_pow (max 1 B),Real.log_pow (_ * _),Real.log_mul (by positivity) (by positivity)]
      linarith only [hy,h₂,h₄,h₁₀,h₇,h₁₄,h₆]
    have hb0 : 0 < bound := by unfold bound; positivity
    have hs0 : 0 < size₀ := by unfold size₀; positivity
    refine (polyBitsBound (by unfold size; positivity : 0 < size) (show 0 ≤ 75*(X*S^2) by positivity) ?_).trans (by linarith only [hy])
    · unfold size size₀
      simp (disch := positivity) only [Real.log_mul,Real.log_rpow]
      have hll : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      rw [Real.log_pow (max 1 (m:ℝ))]
      linarith only [hy,h₂,h₃,h₅,ha,hb',mul_le_mul_of_nonneg_left hll haa]
end Q484.QuantTheta
