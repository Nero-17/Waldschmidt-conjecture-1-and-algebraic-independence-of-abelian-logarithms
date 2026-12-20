import Q484.QuantFull.AlignedTrim
import Q484.MixedFull.JetRowCosts
import Q484.QuantFull.RowConvolution

namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

theorem trimOfCosts {V F I S : Type} [Fintype V] [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    (P Q : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (R : ℝ) (c : ℕ) (cost recv arch : ℝ)
    (fw : complexBallApproximation F) (hr : 0 ≤ R)
    (point : ∀ v, V → receiveField F q place v) (hx : ∀ v a, ‖point v a‖ ≤ 1)
    (data : jetRowCosts q place J (fun u y j m => (jetConvolution (P u y) (Q u y) j).coeff m)
      R c cost recv arch) :
    let raw := fun u => productJet J (fun y => jetConvolution (P u y) (Q u y))
    let Y := JetIndex d J × I
    let embed := fun v => algebraMap F (receiveField F q place v)
    ∃ trim : Matrix Y Y F,
      (1 - trim).rank * ⌊R⌋₊^31 ≤ (2*c) * Fintype.card Y ∧
      (∀ u (σ : F →+* ℂ) i j m,
        ‖σ (((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m)‖ ≤ (2:ℝ)^arch) ∧
      jointEnvelope (K := F) (fun z => ∃ u i j m,
        ((raw u * trim.map (MvPolynomial.C : F →+* MvPolynomial V F)) i j).coeff m = z) cost ∧
      ∀ v (π : Equiv.Perm Y) u i j,
        ‖((((waveShear π (raw u)).map (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))) *
          (waveShear π trim).map (embed v)) i j‖ ≤ (2:ℝ)^recv := by
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := data
  exact alignedTrim q place recvHeight fw sample hs p B c hp R hr hp' bad bad' hf ha H hh hb
    (fun u y => jetConvolution (P u y) (Q u y)) hrow b aa reg reg' A Hbudget hA hcst hb₀ haa
    hbudget hrate aMax hmax point hx arch cost recv hcost harch hrecv

#print axioms trimOfCosts
end Q484.QuantTheta
