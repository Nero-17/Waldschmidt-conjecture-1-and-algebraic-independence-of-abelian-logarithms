import Q484.MixedFull.PhysicalJetCorrections
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

theorem commonPolynomialJetTowerHeight {V F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p B c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (a : S → I → (Fin d → ℕ) → (MvPolynomial V F))
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (a u i k).coeff m = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l ((a u i k).coeff m) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((a u i k).coeff m)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) height ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2 : ℝ) ^ max (B : ℝ) (recvHeight + Real.log ((T.factorial : ℝ)^c) / Real.log 2)) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by

  intro raw T height
  obtain ⟨U, rankU, env, loc, arch⟩ := commonPolynomialJet q place recvHeight fw
    sample hs p B c hp R hr hp' bad bad' hf ha H hh hb a hrow b aa reg reg'
    A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  refine ⟨U, rankU, env, ?_, arch⟩
  intro v i j k m
  apply (loc v i j k m).trans
  apply max_le
  · simpa only [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (le_max_left (B : ℝ) (recvHeight + Real.log ((T.factorial : ℝ)^c) / Real.log 2)))
  · apply le_trans _ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (le_max_right (B : ℝ) (recvHeight + Real.log ((T.factorial : ℝ)^c) / Real.log 2)))
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    have ht : 0 < (T.factorial : ℝ)^c :=
      pow_pos (by exact_mod_cast Nat.factorial_pos T) _
    have he : (2 : ℝ) ^ (Real.log ((T.factorial : ℝ)^c) / Real.log 2) =
        (T.factorial : ℝ)^c := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
        mul_comm (Real.log 2), div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne',
        Real.exp_log ht]
    rw [he]

#print axioms commonPolynomialJetTowerHeight
end Q484.Mixed
