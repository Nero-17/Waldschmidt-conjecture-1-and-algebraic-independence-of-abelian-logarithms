import Q484.QuantFull.PolyArchGrowth
namespace Q484.QuantTheta
open Q484.Mixed Q484.PositiveSection Q484.Scales Q484.Smooth Q484.Local Filter
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem polyScalarGrowth (ρ T : Type) [Fintype ρ] [Fintype T]
    (dim d n b b' p m cut J r N bits : ℕ) (X S Hq HZ HZ' B₀ B₁ G δ : ℝ)
    (hx : 1 ≤ X) (hs : 1 ≤ S) (hl : Real.log X ≤ S^2)
    (hJ : (J:ℝ)+1 ≤ X) (hcut : (cut:ℝ)+2 ≤ X) (hD : ((2*(cut+J)+cut:ℕ):ℝ)+1 ≤ X)
    (ht : (Fintype.card (Fin n ⊕ T):ℝ) ≤ X) (hd : (d:ℝ) ≤ X) (hm : (m:ℝ) ≤ X)
    (hN : 0 < N) (hn : Real.log (N:ℝ) ≤ S)
    (hb : (Fintype.card T:ℝ)*m ≤ X)
    (ht' : Real.log (2*((1:ℝ)+1)^Fintype.card (Fin n ⊕ T)) ≤ S)
    (hp : 0 < p) (hpl : Real.log (p:ℝ) ≤ S)
    (hg : 1 ≤ G) (hgl : Real.log G ≤ S) (hδ : 0 < δ) (hdl : -Real.log δ ≤ S)
    (hbits : (bits:ℝ) ≤ X) (hr : (r:ℝ) ≤ X) (hk : ((cut+J+J:ℕ):ℝ) ≤ X)
    (hB : B₀ ≤ S) (hB' : B₁ ≤ S)
    (hc : (Fintype.card (Unit ⊕ (Option (Fin dim) × ρ)):ℝ) ≤ X)
    (hc' : (Fintype.card (Fin dim ⊕ (Fin dim × Fin dim)):ℝ) ≤ X)
    (hdeg : ((cut+J+(r+(cut+J)*b):ℕ):ℝ)+1 ≤ X)
    (hdeg' : ((cut+J+(r+(cut+J)*b'):ℕ):ℝ)+1 ≤ X)
    (hzero : zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b Hq HZ) ≤ 20*(X*S^2))
    (hzero' : zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b' Hq HZ') ≤ 20*(X*S^2)) :
    let M := (2:ℝ)^bits
    let aa := polyGridBits (mixedGridArchBound ρ dim d cut J r b Hq HZ B₀)
    let D₁ := 2 * (cut + J) + cut
    let B := (Fintype.card T : ℝ) * m
    let bound := (Fintype.card (JetIndex d (J+1)) : ℝ) *
      (((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) *
        ((((cut : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (((cut : ℝ)+1) * (max 1 B)^cut)) *
          (2 ^ Fintype.card (Fin n ⊕ T) * max 1 B)^J))
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)))
    let loss := Real.log (((Fintype.card (JetIndex d (J+1)) : ℝ) + 1) *
        ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))
    let height := mixedGridWordCost ρ dim d cut J r b Hq HZ B₀ +
      (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) + loss + H₂ + loss
    let size₀ := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * ((2:ℝ)^aa*(max 1 (m:ℝ))^J))
    let size := (Fintype.card (JetIndex d (J+1)) : ℝ) *
          (((D₁ : ℝ)+1)^Fintype.card (Fin n ⊕ T) * (size₀*bound))
    let HP := 2 * zeroDiscHeight ρ dim d cut J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) d (cut+J) r b' Hq HZ') +
      B₁ * ((cut+J+(r+(cut+J)*b') : ℕ) : ℝ) + Real.log (J.factorial : ℝ)
    let H := max 0 height
    let aMax := polyGridBits size
    let Braw := polyGridBits (M * G ^ r / δ ^ (cut+J))
    let BP := polyGridBits ((2:ℝ)^Braw * (p:ℝ)^J)
    let BQ := polyGridBits ((p:ℝ)^(cut+J+J))
    let Hbudget := HP / Real.log 2 + BP + (H₂ / Real.log 2 + BQ) + aMax
    H ≤ 60*(X*S^2) ∧ Hbudget ≤ 300*(X*S^2) ∧ BP+BQ ≤ 16*(X*S^2) ∧ aMax ≤ 150*(X*S^2) := by
  intro M aa D₁ B bound H₂ loss height size₀ size HP H aMax Braw BP BQ Hbudget
  have hy : 0 ≤ X*S^2 := by positivity
  have hpr {k : ℕ} (h : (k:ℝ)+1 ≤ X) {y : ℝ} (hu : y ≤ S) : y*k ≤ X*S^2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (hu.trans (show S ≤ S^2 by nlinarith)) (Nat.cast_nonneg k)).trans
      (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ X) (sq_nonneg _))
  have h₁ := polyLogPow hx hs hl hc (le_add_of_nonneg_left (Nat.cast_nonneg _)) hdeg
  have h₂ := polyLogPow hx hs hl hc' (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have h₃ := hpr hdeg hB
  have h₄ := hpr hdeg' hB'
  have h₅ := polyFactBound hx hl (by linarith : (J:ℝ) ≤ X)
  have h₆ : aa ≤ 50*(X*S^2) := by
    unfold aa mixedGridArchBound
    dsimp only
    refine (polyBitsBound (by positivity) (show 0 ≤ 25*(X*S^2) by positivity) ?_).trans (by linarith only [hy])
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp]
    linarith only [hy,h₁,h₂,h₃,max_le (by positivity : 0 ≤ 20*(X*S^2)) hzero]
  obtain ⟨ha,ha',ha'',ha₀⟩ := polyArchGrowth d (Fintype.card (Fin n ⊕ T)) J cut D₁ m N X S aa B
    hx hs hl hJ hcut hD ht hd hm hN hn hb (polyGridBits_nonneg _) h₆ ht'
  have h₇ : BP+BQ ≤ 16*(X*S^2) := polyLocalGrowth p cut J r bits X S G δ hx hs hp hpl hg hgl hδ hdl hbits hr hk
  have h₈ : HP ≤ 42*(X*S^2) := by unfold HP; linarith only [hzero',h₄,h₅]
  have hdiv {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) : x / Real.log 2 ≤ 2*y := by
    have ht₀ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at ht₀
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    nlinarith only [h,mul_le_mul_of_nonneg_right (by linarith only [ht₀] : 1/2 ≤ Real.log 2) hy]
  change H₂ ≤ _ at ha
  change loss ≤ _ at ha'
  change aMax ≤ _ at ha''
  refine ⟨max_le (by positivity) ?_,?_,h₇,ha''⟩
  · unfold height mixedGridWordCost
    linarith only [hy,hzero,h₃,h₁,h₂,ha₀,ha,ha']
  · unfold Hbudget
    linarith only [hy,hdiv h₈ (by positivity),hdiv ha (by positivity),h₇,ha'']
end Q484.QuantTheta
