import Q484.QuantFull.PolyRowCosts
import Q484.MixedFull.JetRowCosts
import Q484.QuantFull.RowConvolution

namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {V F I S : Type} [Fintype V] [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (J : ℕ) (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (bad' : InfinitePlace F → Finset I) (height size R : ℝ) (c : ℕ) (cost recv arch : ℝ)

def GridBudget : Prop :=
  ∃ (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (H : ℝ) (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (A Hbudget recvHeight aMax : ℝ) (f g : FinitePlace F → ℝ),
    height ≤ H ∧ (∀ l, size ≤ (2:ℝ) ^ aa l) ∧
    (sample.Nonempty) ∧ (p^2 ≤ sample.card) ∧ (R^31 ≤ (p:ℝ)) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
    (0 ≤ H) ∧ (ballThreshold F + sample.card * H ≤ B * Real.log 2) ∧
    (0 ≤ A) ∧
    (1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A) ∧
    (∀ w, 0 ≤ b w) ∧ (∀ w, 0 ≤ aa w) ∧
    (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
    (∀ v, aa v ≤ aMax) ∧
    ((B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost) ∧
    (max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv) ∧
    ((2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch) ∧
    (∀ l, f l * g l ≤ (2:ℝ)^b l) ∧
    (∀ l u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m, l ((P u i k).coeff m) ≤ f l) ∧
    (∀ l u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m, l ((Q u i k).coeff m) ≤ g l)

theorem gridBudgetCosts (data : GridBudget q place J P Q bad' height size R c cost recv arch)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m,
      (jetConvolution (P u i) (Q u i) k).coeff m = z) height)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((jetConvolution (P u i) (Q u i) k).coeff m)‖ ≤ size) :
    jetRowCosts q place J (fun u y j m => (jetConvolution (P u y) (Q u y) j).coeff m)
      R c cost recv arch := by
  obtain ⟨sample,p,B,bad,H,b,aa,A,Hbudget,recvHeight,aMax,f,g,hH,hsize,hs,hp,hp',hf,ha,hh,hb,
    hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch,fr,fp,fq⟩ := data
  exact polyRowCosts q place P Q R c cost recv arch sample p B bad bad' H b aa A Hbudget
    recvHeight aMax hs hp hp' hf ha hh hb hA hcst hb₀ haa hbudget hrate hmax hcost hrecv harch
    f g fr fp fq (fun i => (hrow i).mono (fun _ h => h) hH)
    (fun l u i hi k hk m => (reg' l u i hi k hk m).trans (hsize l))

#print axioms gridBudgetCosts
end Q484.QuantTheta
