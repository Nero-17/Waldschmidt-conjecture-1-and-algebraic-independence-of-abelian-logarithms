import JMTowerPhysical
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

theorem commonPhysicalJetWithChosenBudget {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset I) (hs : sample.Nonempty) (p c : ℕ) (hp : p^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (H : ℝ) (hh : 0 ≤ H)
    (a : S → I → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ a u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (a u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (Hbudget : ℝ)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let B := ⌈(ballThreshold F + sample.card * H) / Real.log 2⌉₊
    let A := Real.log (1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1))) / Real.log 2
    let raw := fun u => productJet J (a u)
    let T := sample.card
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ receiveExponent : ℝ, 0 ≤ receiveExponent ∧ ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        (2 : ℝ)^receiveExponent) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  intro B A
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ballThreshold F + sample.card * H ≤ B * Real.log 2 :=
    (div_le_iff₀ hlog).mp (Nat.le_ceil _)
  have hA : 0 ≤ A := by
    apply div_nonneg _ hlog.le
    apply Real.log_nonneg
    exact le_add_of_nonneg_right (by positivity)
  have hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm (Real.log 2) A]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    apply (div_le_iff₀ hlog).mp
    exact le_rfl
  exact commonPhysicalJetForMasked q place recvHeight fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb a hrow b aa reg reg' A Hbudget hA hcst hb₀ haa
    hbudget hrate aMax hmax

end Q484.Mixed
