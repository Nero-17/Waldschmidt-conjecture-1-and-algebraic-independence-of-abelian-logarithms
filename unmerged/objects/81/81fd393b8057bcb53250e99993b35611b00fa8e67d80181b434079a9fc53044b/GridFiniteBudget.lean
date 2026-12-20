import Q484.QuantFull.GridBudget
import Q484.MixedFull.PolyFinitePair
import Q484.MixedFull.JetRowCosts
import Q484.QuantFull.RowConvolution

namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

open Q484.PositiveSection Q484.ReceivingFull

theorem gridFiniteBudget {V F I S : Type} [Fintype V] [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (height size H : ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget aMax : ℝ)
    (hs : sample.Nonempty) (hp : p^2 ≤ sample.card) (hp' : R^31 ≤ (p:ℝ))
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hH : height ≤ H) (hsize : ∀ l, size ≤ (2:ℝ)^aa l)
    (haa : ∀ w, 0 ≤ aa w)
    (hmax : ∀ v, aa v ≤ aMax)
    (HP BP HQ BQ : ℝ) (hBP : 0 ≤ BP) (hBQ : 0 ≤ BQ)
    (he : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (P u y k).coeff m = z) HP)
    (hr : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm w))
        ((P u i k).coeff m)‖ ≤ (2 : ℝ)^BP)
    (he' : jointEnvelope (K := F) (fun z => ∃ u y, ∃ k : Fin d → ℕ, (∑ i, k i) ≤ J ∧
      ∃ m, (Q u y k).coeff m = z) HQ)
    (hr' : ∀ (w : ↥(receivingPlaces F place)) u i, i ∉ bad w.val → ∀ k, (∑ j, k j) ≤ J →
      ∀ m, ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm w))
        ((Q u i k).coeff m)‖ ≤ (2 : ℝ)^BQ)
    (hbudget : HP / Real.log 2 + BP + (HQ / Real.log 2 + BQ) +
        coefficientCost ∅ (fun _ : FinitePlace F => 0) aa ≤ Hbudget)
    (hcost : (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost)
    (hrecv : max ((2 : ℝ)^B) ((2 : ℝ)^(BP+BQ) * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv)
    (harch : (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch) :
    GridBudget q place J P Q bad' height size R c cost recv arch := by
  obtain ⟨b,f,g,hb₀,hbgt,hrate,fr,fp,fq⟩ := polyFinitePair q place P Q bad HP BP HQ BQ
    hBP hBQ he hr he' hr' aa
  exact ⟨sample,p,B,bad,H,b,aa,A,Hbudget,BP+BQ,aMax,f,g,hH,hsize,hs,hp,hp',hf,ha,hh,hb,
    hA,hcst,hb₀,haa,fun s => (hbgt s).trans hbudget,hrate,hmax,hcost,hrecv,harch,fr,fp,fq⟩

#print axioms gridFiniteBudget
end Q484.QuantTheta
