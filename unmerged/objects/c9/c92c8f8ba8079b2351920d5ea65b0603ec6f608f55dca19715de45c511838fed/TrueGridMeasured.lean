import Q484.MixedFull.SampleNumerics
import Q484.MixedFull.MarkedRowBits

namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

variable {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem trueGridMeasured {T : Type} [Fintype T] {N : ℕ} (J : ℕ)
    (a : S → I → (Fin d → ℕ) → F) (x : T → Fˣ) (row : I → ℕ) (y : I → T → Fˣ)
    (χ : S → T → ℤ) (weights : S → Fin d → ℤ)
    (hN : 0 < N) (hrow : ∀ i, row i ≤ N) (hy : ∀ i t, (y i t : F)^N = (x t : F)^row i)
    {U V H₀ : ℝ} (hU : 0 ≤ U) (hχ : ∀ u, (∑ i, |(χ u i : ℝ)|) ≤ U)
    (hw : ∀ u i, |(weights u i : ℝ)| ≤ V)
    (f₀ : FinitePlace F → ℝ) (a₀ : InfinitePlace F → ℝ)
    (hf₀ : ∀ l, 0 ≤ f₀ l) (ha₀ : ∀ l, 0 ≤ a₀ l) (hcost : ∀ v, coefficientCost v f₀ a₀ ≤ H₀)
    (hfin : ∀ (l : FinitePlace F) t, l (x t : F) ≤ Real.exp (f₀ l) ∧ l ((x t : F)⁻¹) ≤ Real.exp (f₀ l))
    (harch : ∀ (l : InfinitePlace F) t, ‖l.embedding (x t : F)‖ ≤ Real.exp (a₀ l) ∧
      ‖l.embedding ((x t : F)⁻¹)‖ ≤ Real.exp (a₀ l))
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H₁ Hreg recvHeight aMax : ℝ)
    (f : FinitePlace F → ℝ) (r : InfinitePlace F → ℝ)
    (ha : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u y j = z) H₁)
    (hf : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → l (a u i k) ≤ Real.exp (f l))
    (hr : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ‖l.embedding (a u i k)‖ ≤ Real.exp (r l))
    (hfpos : ∀ v, 0 ≤ f v) (hrpos : ∀ v, 0 ≤ r v)
    (hreg : ∀ s, coefficientCost s f r ≤ Hreg)
    (hs : sample.Nonempty) (hcard : sample.card = ⌈R^31⌉₊^2)
    (hbad : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hbad' : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hpos : 0 ≤ aMax) :
    let D := (Fintype.card (JetIndex d (J+1)) : ℝ)
    let torus := U * H₀ + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
    let H := H₁ + torus + Real.log (D+1)
    let Hbudget := (Hreg + torus + Real.log D) / Real.log 2
    let n := sample.card
    let B := ⌈(ballThreshold F + n * H) / Real.log 2⌉₊
    let A := (2*(c:ℝ)+2)*((n:ℝ)+c+1)
    let b := fun v : FinitePlace F =>
      (f v + (U*f₀ v + Real.log ((v (J.factorial : F))⁻¹))) / Real.log 2
    0 ≤ H →
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) →
    (∀ v, (r v + (U*a₀ v + J * Real.log (max 1 V)) + Real.log D) / Real.log 2 ≤ aMax) →
    ((B:ℝ) + Hbudget + c*(n:ℝ)^2 + A) * Real.log 2 ≤ cost →
    max (B:ℝ) (recvHeight+c*(n:ℝ)^2) ≤ recv →
    aMax + A ≤ arch →
    jetRowCosts q place J (fun u i₀ j (_ : Unit) => jetConvolution (a u i₀) (torusJet (y i₀) (χ u) (fun i => (weights u i : F))) j)
      R c cost recv arch := by
  intro D torus H Hbudget n B A b hH hrecv hmax hc hrx hax
  let aa := fun v : InfinitePlace F =>
    (r v + (U*a₀ v + J * Real.log (max 1 V)) + Real.log D) / Real.log 2
  have hD : 1 ≤ D := by
    let _ : Nonempty (JetIndex d (J+1)) := ⟨⟨fun _ => 0, by simp [jetDegree]⟩⟩
    unfold D
    exact_mod_cast (Fintype.card_pos (α := JetIndex d (J+1)))
  obtain ⟨hb,haa,hg,hg',hh⟩ :=
    markedRowBits f f₀ r a₀ J (V := V) hU hD hfpos hrpos hf₀ ha₀ hreg hcost
  obtain ⟨hB,hA,hslot,hbudget,hrate,harch'⟩ :=
    sampleNumerics n c (ballThreshold F + n * H) Hbudget recvHeight aMax cost recv arch hpos hc hrx hax
  exact trueGridCosts q place J a x row y χ weights hN hrow hy hU hχ hw f₀ a₀ hf₀ ha₀ hcost hfin harch
    R c cost recv arch sample ⌈R^31⌉₊ B bad bad' H₁ b aa A Hbudget recvHeight aMax
    (fun v => Real.exp (f v)) (fun v => Real.exp (r v)) ha hf hr
    ⟨hg,hg',hs,hcard.ge,Nat.le_ceil _,hbad,hbad',hH,hB,hA,hslot,hb,haa,hh,hrecv,hmax,
      hbudget,hrate,harch'⟩

#print axioms trueGridMeasured
end Q484.Mixed

