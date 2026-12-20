import Q484.MixedFull.TrueRowJoint
import Q484.MixedFull.TrueRowConvolution
import Q484.MixedFull.JetRowCosts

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

theorem trueRowCosts (J : ℕ) (a t : S → I → (Fin d → ℕ) → F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
    (bad' : InfinitePlace F → Finset I) (H₁ H₂ : ℝ) (b : FinitePlace F → ℝ)
    (aa : InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ)
    (f g : FinitePlace F → ℝ) (r s : InfinitePlace F → ℝ)
    (ha : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ a u y j = z) H₁)
    (ht : ∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ t u y j = z) H₂)
    (hf : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → l (a u i k) ≤ f l)
    (hg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → l (t u i k) ≤ g l)
    (hr : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ‖l.embedding (a u i k)‖ ≤ r l)
    (hs : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ‖l.embedding (t u i k)‖ ≤ s l)
    (hfg : ∀ l, f l * g l ≤ (2:ℝ)^b l)
    (hrs : ∀ l, (Fintype.card (JetIndex d (J+1)) : ℝ) * (r l * s l) ≤ (2:ℝ)^aa l)
    (budget : let H := H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
    sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
    0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
    0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
    (∀ w, 0 ≤ b w) ∧ (∀ w, 0 ≤ aa w) ∧
    (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
    (∀ v, aa v ≤ aMax) ∧
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch) :
    jetRowCosts q place J (fun u y j (_ : Unit) => jetConvolution (a u y) (t u y) j)
      R c cost recv arch := by
  let H := H₁ + H₂ + Real.log ((Fintype.card (JetIndex d (J+1)) : ℝ) + 1)
  obtain ⟨hn,hp,hR,hb,hb',hH,hB,rest⟩ := budget
  refine ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,
    hn,hp,hR,hb,hb',hH,hB,?_,?_,?_,rest⟩
  · intro y
    exact trueRowJoint (fun u => a u y) (fun u => t u y) (ha y) (ht y)
  · intro l u i hi k hk _
    exact (trueRowFinite l (a u i) (t u i) (hf l u i hi) (hg l u i hi) k hk).trans (hfg l)
  · intro l u i hi k hk _
    exact (trueRowArch l.embedding (a u i) (t u i) (hr l u i hi) (hs l u i hi) k hk).trans (hrs l)

#print axioms trueRowCosts
end Q484.Mixed

