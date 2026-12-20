import Q484.HeightFull.ChosenJetIdealRows
import Q484.Local.WeightedLetterIdentity
import Q484.HeightFull.ChosenSampleFee
import Q484.SignedFull.DirectPsiRowNumbers
import Q484.SignedFull.DirectPsiRowArch
import Q484.SignedFull.DirectPsiRowFactor

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {F I S V : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem psiRawIdealRows (J : ℕ) (p : S → MvPolynomial V F)
    (raw : I → V → (Fin d → ℕ) → F) (R : ℝ) (c : ℕ) (Y recvHeight : ℝ)
    (sample : Finset I) (bad : FinitePlace F → Finset I) (bad' : InfinitePlace F → Finset I)
    (D : I → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (r : I → InfinitePlace F → ℝ) (s : InfinitePlace F → ℝ)
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ u y k, (∑ j,k j) ≤ J → IdealClears (D y) (letterCoeff (p u) (raw y) k))
    (hr : ∀ y v, 0 ≤ r y v) (hs : ∀ v, 0 ≤ s v)
    (hall : ∀ (v : InfinitePlace F) u y k, (∑ j,k j) ≤ J →
      ‖v.embedding (letterCoeff (p u) (raw y) k)‖ ≤ Real.exp (r y v))
    (hgood : ∀ (v : InfinitePlace F) u y, y ∉ bad' v → ∀ k, (∑ j,k j) ≤ J →
      ‖v.embedding (letterCoeff (p u) (raw y) k)‖ ≤ Real.exp (s v))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v → ∀ n : ℕ,
      D y ≤ v.maximalIdeal.asIdeal ^ n → L ≤ v.maximalIdeal.asIdeal ^ n)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) u y, y ∉ bad v.val →
      ∀ k, (∑ j,k j) ≤ J →
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
        (letterCoeff (p u) (raw y) k)‖ ≤ (2:ℝ)^recvHeight)
    (hsize : sample.card = ⌈R^31⌉₊^2)
    (hb : ∀ l (x : I), (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hb' : ∀ l (x : I), (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hcn : c ≤ sample.card) (hR : 2 ≤ R) (hy : R^200 ≤ Y)
    (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hcost : ∀ y, normalizedLogNorm (D y) + coefficientCost ∅ (fun _ => 0) (r y) ≤ Y*Real.log 2)
    (hprice : normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s ≤ Y*Real.log 2)
    (hsmax : ∀ v, s v ≤ Y*Real.log 2) (hheight : 0 ≤ recvHeight) (hrecv : recvHeight ≤ Y) :
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  have hy1 : 1 ≤ Y := (one_le_pow₀ (by linarith : 1 ≤ R)).trans hy
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : sample.Nonempty := by
    apply Finset.card_pos.mp
    rw [hsize]
    have hr' : 0 < R := by linarith
    positivity
  obtain ⟨hp,hnum,B,hball,hB⟩ :=
    chosen_sample_fee (F:=F) sample R Y (Y*Real.log 2) hR hy1 hsize hf le_rfl
  obtain ⟨hfac,ha⟩ := psiRowFactor sample.card c R Y hR hy hnum hcn
  have hA := (directPsiRowA_le sample.card c hcn).trans ha
  obtain ⟨hco,hre,har⟩ := psiRowNumbers sample.card c B R Y
    (normalizedLogNorm L + coefficientCost ∅ (fun _ => 0) s) recvHeight
    (directPsiRowA sample.card c) Y hR hy1 hB hprice hfac hA le_rfl hrecv
  exact chosenJetIdealRows q place J (fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k)
    R c _ _ _ sample ⌈R^31⌉₊ B bad bad' (Y*Real.log 2) (directPsiRowA sample.card c)
    recvHeight Y D L r s hD hL (fun u y k hk _ => hclear u y k hk) hr hs
    (fun v u y k hk _ => hall v u y k hk) (fun v u y hy k hk _ => hgood v u y hy k hk)
    hord (fun v u y hy k hk _ => hrec v u y hy k hk) hcost
    ⟨hne,hsize.ge,hp,hb,hb',by positivity,hball,directPsiRowA_nonneg _ _,directPsiRowA_bound _ _,
      hheight,fun v => (div_le_iff₀ hlog).mpr (hsmax v),hco,hre,
      (directPsiRowArch sample.card c (by linarith : 0 ≤ Y)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) har)⟩

#print axioms psiRawIdealRows
end Q484.Signed.Direct
