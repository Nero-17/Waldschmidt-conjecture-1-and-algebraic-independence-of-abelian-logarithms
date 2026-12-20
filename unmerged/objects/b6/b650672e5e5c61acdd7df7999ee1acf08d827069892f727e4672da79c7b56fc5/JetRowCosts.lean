import Q484.MixedFull.PhysicalJetCorrections
import Q484.MixedFull.TrimSample
import Q484.MixedFull.CommonRankBudget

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

def jetRowCosts (J : ℕ) {E : Type} (a : S → I → (Fin d → ℕ) → E → F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ) : Prop :=
    ∃ (sample : Finset I) (p B : ℕ) (bad : FinitePlace F → Finset I)
      (bad' : InfinitePlace F → Finset I) (H : ℝ) (b : FinitePlace F → ℝ)
      (aa : InfinitePlace F → ℝ) (A Hbudget recvHeight aMax : ℝ),
    sample.Nonempty ∧ p^2 ≤ sample.card ∧ R^31 ≤ (p:ℝ) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) ∧
    (∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c) ∧
    0 ≤ H ∧ ballThreshold F + sample.card * H ≤ B * Real.log 2 ∧
    (∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, a u i k m = z) H) ∧
    (∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l (a u i k m) ≤ (2 : ℝ) ^ b l) ∧
    (∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding (a u i k m)‖ ≤ (2 : ℝ) ^ aa l) ∧
    0 ≤ A ∧ 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ A ∧
    (∀ w, 0 ≤ b w) ∧ (∀ w, 0 ≤ aa w) ∧
    (∀ s, coefficientCost s b aa ≤ Hbudget) ∧
    (∀ v : ↥(primesOverFinset place (𝓞 F)), b (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost q recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v))) ∧
    (∀ v, aa v ≤ aMax) ∧
    (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 ≤ cost ∧
    max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^recv ∧
    (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^arch

variable {R : ℝ} {c J : ℕ} {cost recv arch : ℝ}

theorem physicalJetCosts (fw : complexBallApproximation F) (hr : 0 ≤ R)
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c cost recv arch) :
    let raw := fun u => productJet J (a u)
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) cost ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤ (2:ℝ)^recv) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤ (2:ℝ)^arch) := by
  intro raw
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := data
  obtain ⟨U,rank,env,fin,cplx⟩ := commonPhysicalJet (J:=J) q place recvHeight fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb a (fun i => (hrow i).mono (by
      rintro z ⟨u,k,hk,hz⟩
      exact ⟨u,k,hk,(),hz⟩) le_rfl) b aa
    (fun l u i h k hk => reg l u i h k hk ()) (fun l u i h k hk => reg' l u i h k hk ())
    A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  exact ⟨U,rank,env.mono (fun _ h => h) hcost,
    fun v i j k => (fin v i j k).trans hrecv,
    fun τ i j k => (cplx τ i j k).trans harch⟩

#print axioms physicalJetCosts

theorem polynomialJetCosts {V : Type} (fw : complexBallApproximation F) (hr : 0 ≤ R)
    (a : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (data : jetRowCosts q place J (fun u y k m => (a u y k).coeff m) R c cost recv arch) :
    let raw := fun u => productJet J (a u)
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k m, ((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m = z) cost ∧
      (∀ v i j k m, ‖algebraMap F (receiveField F q place v) (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤ (2:ℝ)^recv) ∧
      (∀ (τ : F →+* ℂ) i j k m, ‖τ (((raw i * U.map (MvPolynomial.C : F →+* MvPolynomial V F)) j k).coeff m)‖ ≤ (2:ℝ)^arch) := by
  intro raw
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := data
  obtain ⟨U,rank,env,fin,cplx⟩ := commonPolynomialJet (J:=J) q place recvHeight fw sample hs p B c hp R hr hp'
    bad bad' hf ha H hh hb a hrow b aa reg reg'
    A Hbudget hA hcst hb₀ haa hbudget hrate aMax hmax
  exact ⟨U,rank,env.mono (fun _ h => h) hcost,
    fun v i j k m => (fin v i j k m).trans hrecv,
    fun τ i j k m => (cplx τ i j k m).trans harch⟩

#print axioms polynomialJetCosts
end Q484.Mixed

