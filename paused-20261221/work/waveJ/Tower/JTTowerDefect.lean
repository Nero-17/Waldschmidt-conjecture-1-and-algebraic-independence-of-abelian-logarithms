import Q484.SignedFull.SingleSampleGrid83
import JMTowerPhysical
import Q484.Local.SynchronousSample
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

/-- The first right correction and the translated bad rows use the very same
sample. The row count consumes its exact cardinality, with no density assumption
at exponent 40 on the initial test sets. -/
theorem towerPhysicalDefectAndRows {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (p B c bound : ℕ) (hp : 0 < p)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (p:ℝ))
    (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (support : Finset (FinitePlace F))
    (outside : ∀ l ∉ support, bad l = ∅)
    (finiteBound : ∀ l ∈ support, (bad l).card ≤ bound)
    (archBound : ∀ w, (bad' w).card ≤ bound)
    (small : (p^2 * p^2) * Fintype.card I ^ (p^2 - 1) +
      ((support.card + Fintype.card (InfinitePlace F)) * Fintype.card I) *
        ((p^2).choose c * (bound^c * Fintype.card I ^ (p^2 - c))) <
      Fintype.card I ^ (p^2))
    (H : ℝ) (hh : 0 ≤ H) (hb : ballThreshold F + (p^2 : ℕ) * H ≤ B * Real.log 2)
    (a : S → I → (Fin d → ℕ) → F)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ a u i k = z) H)
    (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (a u i k) ≤ (2 : ℝ) ^ b l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (a u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (A Hbudget : ℝ) (hA : 0 ≤ A)
    (hcst : 1 + c * ((((p^2 : ℕ) : ℝ)+1)^c * ((((p^2 : ℕ) : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ q, coefficientCost q b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := (p^2 : ℕ)
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ receiveExponent : ℝ, 0 ≤ receiveExponent ∧ ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ l, p^2 * (bad l).card ≤ Fintype.card I * c) ∧
      (∀ w, p^2 * (bad' w).card ≤ Fintype.card I * c) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        (2 : ℝ)^receiveExponent) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  obtain ⟨sample, hs, hcard, hf, ha⟩ :=
    finiteSynchronousSample p c bound hp support bad bad' outside finiteBound archBound small
  have hle : p^2 ≤ sample.card := hcard.ge
  rw [← hcard] at hb hcst
  have result := commonPhysicalJetForMasked q place recvHeight fw sample hs p B c hle R hr hp'
    bad bad' hf ha H hh hb a hrow b aa reg reg' A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  have rows (E : Finset I) (he : ∀ x, (sample.filter fun y => x+y ∈ E).card ≤ c) :
      p^2 * E.card ≤ Fintype.card I * c := by
    have h := (Q484.HeightGrid.rank83SampleGrid sample E ∅ c 0 0 (Equiv.refl I)
      he (by simp)).1
    have hid : (Finset.univ.filter fun y : I => (Equiv.refl I) y ∈ E) = E := by
      ext y
      rw [Finset.mem_filter, Equiv.refl_apply, and_iff_right (Finset.mem_univ y)]
    rw [hid, hcard] at h
    exact h
  obtain ⟨e, he, U, hu, hrest⟩ := result
  refine ⟨e, he, U, hu, fun l => rows (bad l) (hf l), fun w => rows (bad' w) (ha w), ?_⟩
  simpa only [hcard] using hrest

/-- Downstream deletion count for the first correction's marked rows.
The chart deletions, when present, require their own budget. -/
theorem towerPhysicalMarkedCount {I : Type} [Fintype I] (E : Finset I)
    (p c : ℕ) (R : ℝ) (hp : 0 < p)
    (rows : p^2 * E.card ≤ Fintype.card I * c)
    (room : c * ⌊R⌋₊^40 ≤ p^2) :
    E.card * ⌊R⌋₊^40 ≤ Fintype.card I := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p^2 by positivity)
  calc
    _ = (p^2 * E.card) * ⌊R⌋₊^40 := by ring
    _ ≤ (Fintype.card I * c) * ⌊R⌋₊^40 := Nat.mul_le_mul_right _ rows
    _ = Fintype.card I * (c * ⌊R⌋₊^40) := by ring
    _ ≤ Fintype.card I * p^2 := Nat.mul_le_mul_left _ room
    _ = _ := Nat.mul_comm _ _

end Q484.Mixed
