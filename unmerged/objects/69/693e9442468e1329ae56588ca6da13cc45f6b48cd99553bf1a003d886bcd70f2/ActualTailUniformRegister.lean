import Q484.SignedFull.ActualTailUniformNode
import Q484.SignedFull.ActualTailNodeRegister
import Q484.SignedFull.UniformGeometry
import Q484.SignedFull.ActualTailNodeGeometry
import Q484.SignedFull.UniformTail

import Q484.SignedFull.TrimmedLiftedPair
import Q484.SignedFull.ActualTailPlaces
import Q484.SignedFull.ActualTailTrimArch
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion NumberField IsDedekindDomain
open scoped Fin.CommRing NumberField
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
open Q484.Signed Q484.Scales Filter Asymptotics
theorem uniformGeometryRegister {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d₁ : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d₁) {C₁ : ℝ}
    (ha₀ : 0 < exponent d₁ k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) (c₁ Cbad : ℕ) {c₂ z₁ E₁ : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c₂) (hc : 0 < c₂) (hz : 41 ≤ z₁)
    (hz₀ : 10*c₂ ≤ z₁) (hCz : C₁ ≤ z₁) (hE : 6*z₁+1 ≤ E₁)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∀ᶠ j₀ in atTop,
    let ρ₀ := smoothR (seq j₀)
    ∀ {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [Algebra K ℂ] [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim l : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {chart : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,chart.U) → Γ(E.total.left,chart.U)}
    (ctrl : jetControl E params good ep chart H δ)
    (hD : SectionDirectionsL (E := E) chart params good D)
    (τ : F →ₐ[K] ℂ) 
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))

    {N : ℕ} [NeZero N]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) {S : Type} [Fintype S] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    (p : ℕ) [prime : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (J : ℕ) [Nonempty (JetIndex l J)],
    let W := ↥(primesOverFinset place (𝓞 F))
    let Kv := receiveField F p place
    let embed := fun w : W => algebraMap F (Kv w)

    ∀ (φ : ∀ w, Kv w →+* L)
    (iso : ∀ w, Isometry (φ w)) (σ : W → F →ₐ[K] L)
    (compat : ∀ w a, φ w (embed w a) = σ w a)
    (z : W → vectorPoints E T L) (b : W → Fin n ⊕ T → ZMod N)
    (row col : J₀ → I₀) (scale : ℕ) (idx : Fin n ⊕ T → Option (MarkIndex I₀ J₀))
    (point : ∀ w, MarkParam I₀ J₀ → Kv w)
    (except : W → S → Finset (FullGrid (Fin n ⊕ T) N))
    (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (bits d : ℕ) (hq : ∀ w u m, ‖σ w ((q u).coeff m)‖ ≤ (2:ℝ)^bits)
    (hdeg : ∀ u, (q u).totalDegree ≤ d)
    (hsmall : ‖(p : L)‖ < 1) (hN : ¬ p ∣ N)
    (hrp : δ ^ (p - 1) ≤ ‖(p : L)‖)
    (χ : S → T → ℤ) (t : Fin l) (weights : S → Fin l → ℤ)
    (prec : ℝ) (hc : bits * Real.log 2 + d * Real.log (max 1 H) + J * Real.log (1/δ) ≤
      2 * prec * Real.log 2)
    (zero : ep 0 = 0)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ht : ∀ i : Fin N, ‖(i.val : L)/N‖ ≤ 1)
    (shift : ∀ w (j : ℕ) u, receivingVector E T (σ w) (j • Q + label u) =
      j • z w + receivingVector E T (σ w) (label (u + j • b w)))
    (goodRows : ∀ w u, ∀ x ∉ except w u, ∀ a : Option (Fin n ⊕ T),
      rowBound E chart.U chart.coord H (receivingVector E T (σ w) (gridBlock 0 label x a)).1 ∧
      rowBound E chart.U chart.coord H (receivingVector E T (σ w) (gridBlock 0 label (markAddEquiv (b w) x) a)).1 ∧
      rowBound E chart.U chart.coord H (receivingVector E T (σ w) (gridBlock Q label x a)).1),
    let arg := fun w => chartArgument row col scale (point w) ∘ idx
    let v := fun w => φ w ∘ arg w
    (∀ w i, ‖v w i‖ ≤ δ/2) →
    (∀ w (j : ℕ), (j • z w).1 = ep (((j : L) / N) • (v w ∘ Sum.inl))) →
    (∀ w (j : Fin N) i, ((j.val • z w).2.toMul i : L) =
      NormedSpace.exp (((j.val : L) / N) * v w (.inr i))) →
    let A := max J ⌈44 * prec⌉₊
    let weight := fun u i => (weights u i : F)
    let Zrow := fun u (x : FullGrid (Fin n ⊕ T) N) => Q484.Mixed.jetConvolution
      (letterCoeff (q u) (mixedCoordinates e h chart D ((x.1.val:F)/N)
        (fun i => (gridBlock Q label x (i.map e)).1)))
      (torusJet (x.1.val • Q + label x.2.1).2.toMul (χ u) (weight u))
    let poly := fun u (y : FullGrid (Fin n ⊕ T) N) => Q484.Mixed.jetConvolution
      (fun k : Fin l → ℕ => mixedGridPolynomial e h chart D label y A (max J (∑ s, k s)) (q u) k)
      (correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul (χ u) t
        (markedWeight (Fin n) (χ u) t (weight u)) A)
    let perm := fun w => (markAddEquiv (b w)).toEquiv
    ∀ (recvHeight : ℝ)
    (fw : complexBallApproximation F)
    (sample : Finset (FullGrid (Fin n ⊕ T) N)) (hs : sample.Nonempty) (sampleSize B : ℕ) (hp : sampleSize^2 ≤ sample.card)
    (hp' : ρ₀^31 ≤ (sampleSize:ℝ))
    (bad : FinitePlace F → Finset (FullGrid (Fin n ⊕ T) N)) (bad' : InfinitePlace F → Finset (FullGrid (Fin n ⊕ T) N))
    (hf : ∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad l).card ≤ c₁)
    (ha : ∀ l (x : FullGrid (Fin n ⊕ T) N), (sample.filter fun y => x+y ∈ bad' l).card ≤ c₁)
    (height : ℝ) (hh : 0 ≤ height) (hb : ballThreshold F + sample.card * height ≤ B * Real.log 2)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ Zrow u i k = z) height)
    (finiteB : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (Zrow u i k) ≤ (2 : ℝ) ^ finiteB l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (Zrow u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (fee Hbudget : ℝ) (hA : 0 ≤ fee)
    (hcst : 1 + c₁ * (((sample.card : ℝ)+1)^c₁ * (((sample.card : ℝ)+1)^c₁ + 1)) ≤ (2 : ℝ) ^ fee)
    (hb₀ : ∀ w, 0 ≤ finiteB w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ p, coefficientCost p finiteB aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), finiteB (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost p recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (hpoly : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (poly u i k).coeff m = z) height)
    (regPoly : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l ((poly u i k).coeff m) ≤ (2 : ℝ) ^ finiteB l)
    (regPoly' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((poly u i k).coeff m)‖ ≤ (2 : ℝ) ^ aa l)
    (M : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ M)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c₁) ≤ (2:ℝ)^M),

    seq j₀ ≤ N →
    (∀ w u, (except w u).card * N^2 ≤ Cbad * Nat.card (FullGrid (Fin n ⊕ T) N)) →
    let deleted := ⌊(Fintype.card (JetIndex l J × FullGrid (Fin n ⊕ T) N):ℝ)/ρ₀^31⌋₊
    let raw := fun u => productJet J (Zrow u)
    let π := fun w => productPerm l J (perm w)
    let op := fun w u => waveShear (π w) (productJet J (poly u))
    let e₀ := ⌈M / (Real.log p / Real.log 2)⌉₊
    ActualTailNodeWith J Kv embed row col scale idx point perm poly Zrow sample p B c₁ deleted ρ₀ Hbudget fee aMax M prec
      (fun U corr lift =>
        ∃ T₀ : Matrix (JetIndex l J × FullGrid (Fin n ⊕ T) N) (JetIndex l J × FullGrid (Fin n ⊕ T) N) F,
        corr = (fun w => waveShear (π w) T₀) ∧
        ∀ (marks : MarkIndex I₀ J₀ → ℤ) {length s : ℕ} (H₀ N₀ : ℕ) (radius : ℝ)
          (digits : Fin (length*s) × Bool → ℤ → List S),
          RealizedNodeRegister (Base := Base) r (seq j₀) k₁ d₁ power (deg j₀) (heightLoss j₀) loss C₁ E₁ z₁ t₀
            row col scale idx marks H₀ N₀ radius digits Kv embed point op raw U T₀ π lift deleted p e₀ M prec
            (2*(A+J)+A+(A+J)) (Fintype.card (Fin n ⊕ T))
            ((2:ℝ)^aMax + c₁ * (((sample.card:ℝ)+1)^c₁ * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c₁ + 1)))
            ((Fintype.card (JetIndex l J × FullGrid (Fin n ⊕ T) N) : ℝ) *
            (Real.exp (ballThreshold F) * (p:ℝ)^(2*e₀+⌈40*prec/(Real.log p / Real.log 2)⌉₊+1) / (p:ℝ)^e₀)^2) ∧
          TrimmedWordSample row col scale idx r H₀ N₀ radius digits Kv embed point op raw U corr lift M prec) (2*(A+J)+A+(A+J)) := by
  filter_upwards [uniformGeometryNode hm hdeg hr hlg hk hdim₀ ha₀ hC loss power hloss hlog
      t₀ c₁ Cbad hc₀ hc hz hz₀ hCz hE I₀ J₀ r] with j₀ geo
  intro ρ₀ K F L T _ _ _ _ _ _ _ _ _ _ _ _ V E ρ _ n dim l base params good ep chart H δ D ctrl hD τ e h
    N _ label Q S _ Base _ _ _ _ p _ place _ _ J _
    W Kv embed φ iso σ compat z b row col scale idx point except q bits d hq hdeg
    hsmall hN hrp χ t weights prec hc zero add hd hd1 ht shift goodRows arg v hv hz hexp
    A weight Zrow poly perm recvHeight fw sample hs sampleSize B hp hp' bad bad'
    hf ha height hh hb hrow finiteB aa reg reg' fee Hbudget hA hcst hb₀ haa hbudget hrate
    aMax hmax hpoly regPoly regPoly' M hP hM hsize hN₀ hexcept deleted raw π op e₀
  have result := geo ctrl hD τ e h label Q p place J φ iso σ compat z b
    row col scale idx point except q bits d hq hdeg hsmall hN hrp χ t weights prec hc zero
    add hd hd1 ht shift goodRows hv hz hexp recvHeight fw sample hs sampleSize B hp hp'
    bad bad' hf ha height hh hb hrow finiteB aa reg reg' fee Hbudget hA hcst hb₀ haa hbudget
    hrate aMax hmax hpoly regPoly regPoly' M hP hM hsize hN₀ hexcept
  obtain ⟨T',hT,ht',U,Z,hz',hu,hd',hc',lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,
    ⟨⟨T₀,heq,regis⟩,nodes⟩,pair⟩ := result
  refine ⟨T',hT,ht',U,Z,hz',hu,hd',hc',lift,archU,archT,archL,archR,den,env,rk,envU,envL,rank,
    ⟨⟨T₀,heq,?_⟩,nodes⟩,pair⟩
  intro marks length s H₀ N₀ radius digits
  obtain ⟨reg₀,word₀⟩ := regis marks H₀ N₀ radius digits
  refine ⟨realized_node_register (Base := Base) r (seq j₀) k₁ d₁ power (deg j₀) (heightLoss j₀) loss C₁ E₁ z₁ t₀
    row col scale idx marks H₀ N₀ radius digits Kv embed point op raw U T₀ π lift deleted p e₀ M prec
    _ _ _ _ reg₀ ?_,word₀⟩
  intro w ψ L₀ i bound hb' u j hj
  have heq' : waveShear (π w) T' = waveShear (π w) T₀ := congrFun heq w
  rw [← heq']
  exact nodes w ψ L₀ i bound hb' u j hj

#print axioms uniformGeometryRegister
end Q484.ReceivingFull
