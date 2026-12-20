import Q484.MixedFull.JetRowCosts
import Q484.QuantFull.RowConvolution

namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

theorem polyRowCosts {V F I S : Type} [Fintype V] [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ)
    (hs : sample.Nonempty) (hp : p^2 ≤ sample.card) (hp' : R^31 ≤ (p:ℝ))
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hh : 0 ≤ H) (hb : ballThreshold F + sample.card * H ≤ B * Real.log 2)
    (hA : 0 ≤ A)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A)
    (hb₀ : ∀ w, 0 ≤ b w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ s, coefficientCost s b aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (hmax : ∀ v, aa v ≤ aMax)
    (hcost : (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost)
    (hrecv : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv)
    (harch : (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch)
    (f g : FinitePlace F → ℝ)
    (fr : ∀ l, f l * g l ≤ (2:ℝ)^b l)
    (fp : ∀ l u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m, l ((P u i k).coeff m) ≤ f l)
    (fq : ∀ l u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m, l ((Q u i k).coeff m) ≤ g l)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m,
      (jetConvolution (P u i) (Q u i) k).coeff m = z) H)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((jetConvolution (P u i) (Q u i) k).coeff m)‖ ≤ (2 : ℝ) ^ aa l) :
    jetRowCosts q place J (fun u y j m => (jetConvolution (P u y) (Q u y) j).coeff m)
      R c cost recv arch := by
  refine ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,
    hrow,?_,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩
  intro l u i hi k hk m
  exact (rowConvolutionFinite l _ _ (fp l u i hi) (fq l u i hi) _ hk m).trans (fr l)

#print axioms polyRowCosts
end Q484.QuantTheta
