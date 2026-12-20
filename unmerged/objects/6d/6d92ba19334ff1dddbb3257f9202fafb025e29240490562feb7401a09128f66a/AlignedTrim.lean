import Q484.MixedFull.PhysicalJetCorrections
import Q484.MixedFull.TrimSample
namespace Q484.QuantTheta
open Q484.Mixed Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem alignedTrim {V F I S : Type} [Fintype S] [Field F] [NumberField F]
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
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (point : ∀ v, V → receiveField F q place v) (hx : ∀ v a, ‖point v a‖ ≤ 1)
    (limit cost value : ℝ)
    (hcost : (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) *
      Real.log 2 ≤ cost)
    (harch : (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c *
      ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^limit)
    (hval : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤
      (2:ℝ)^value) :
    let raw := fun u => productJet J (a u)
    let Y := JetIndex d J × I
    let embed := fun v => algebraMap F (receiveField F q place v)
    ∃ trim : Matrix Y Y F,
      (1 - trim).rank * ⌊R⌋₊^31 ≤ (2*c) * Fintype.card Y ∧
      (∀ u (σ : F →+* ℂ) i j m,
        ‖σ (((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤ (2:ℝ)^limit) ∧
      jointEnvelope (K := F) (fun z => ∃ u i j m,
        ((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m = z) cost ∧
      ∀ v (π : Equiv.Perm Y) u i j,
        ‖((((waveShear π (raw u)).map (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))) *
          (waveShear π trim).map (embed v)) i j‖ ≤ (2:ℝ)^value := by
  intro raw Y embed
  obtain ⟨trim,hrank,hjoint,hrecv,hsize⟩ := commonPolynomialJet (J := J)
    q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb a hrow b aa
    reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  refine ⟨trim,?_,fun u σ i j m => (hsize σ u i j m).trans harch,
    hjoint.mono (fun _ h => h) hcost,?_⟩
  · have h : ((1-trim).rank : ℝ) * (⌊R⌋₊ : ℝ)^31 ≤ (2*(c:ℝ)) * Fintype.card Y := by
      rw [mul_comm (2*(c:ℝ))]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.floor_le hr) 31) (Nat.cast_nonneg _)) hrank
    exact_mod_cast h
  · intro v π u i j
    exact (trimSample_unit (embed v) (point v) π (raw u) trim
      (le_max_of_le_left (by positivity)) (hx v) (hrecv v u) i j).trans hval

#print axioms alignedTrim
end Q484.QuantTheta
