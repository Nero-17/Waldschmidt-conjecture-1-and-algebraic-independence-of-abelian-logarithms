import JTTowerDefect
namespace Q484.Mixed
open Q484.MovingCompare Q484.Division
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4400000

theorem towerPhysicalRegularUnion {F I S : Type} [Fintype S] [Field F] [NumberField F]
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
    (room : (c+c) * ⌊R⌋₊^40 ≤ p^2) (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax) :
    let raw := fun u => productJet J (a u)
    let T := (p^2 : ℕ)
    let height := (B + Hbudget + Real.log ((T.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ receiveExponent : ℝ, 0 ≤ receiveExponent ∧ ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      (∀ l w, (bad l ∪ bad' w).card * ⌊R⌋₊^40 ≤ Fintype.card I) ∧

      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) height ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤
        (2 : ℝ)^receiveExponent) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤
        (2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) := by
  obtain ⟨e, he, U, hu, hf, ha, rest⟩ :=
    towerPhysicalDefectAndRows q place recvHeight fw p B c bound hp R hr hp'
      bad bad' support outside finiteBound archBound small H hh hb a hrow b aa reg reg'
      A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  refine ⟨e, he, U, hu, ?_, rest⟩
  intro l w
  apply towerPhysicalMarkedCount _ p (c+c) R hp _ room
  calc
    _ ≤ p^2 * ((bad l).card + (bad' w).card) :=
      Nat.mul_le_mul_left _ (Finset.card_union_le _ _)
    _ ≤ Fintype.card I * (c+c) := by
      rw [Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add (hf l) (ha w)

#print axioms towerPhysicalRegularUnion
end Q484.Mixed
