import Q484.HeightFull.ChosenOddLetters
import Q484.HeightFull.ChosenGoodRowsPlaces
import Q484.SignedFull.ActualTailPlaces
import Q484.SignedFull.ActualTailTrimArch
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true


open Q484.Mixed Q484.General

open Q484.HeightGrid Q484.Crystal Q484.Arch
set_option maxHeartbeats 8500000
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Criterion NumberField IsDedekindDomain
open scoped Fin.CommRing NumberField
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 18000000
def ChosenOddResult {I V F W S : Type} [Field F] [NumberField F]
    {d : ℕ} (J : ℕ)
    [DecidableEq I] [Fintype I] (K : W → Type) [∀ w, NormedField (K w)] [∀ w, IsUltrametricDist (K w)]
    (σ : ∀ w, F →+* K w)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (x : ∀ w, MarkParam I₀ J₀ → K w) (shift : W → Equiv.Perm I)
    (poly : S → I → (Fin d → ℕ) → MvPolynomial V F)
    (a : S → I → (Fin d → ℕ) → F) (sample : Finset I) (q B c deleted : ℕ)
    (except : W → S → Finset I)
    (B₁ : ℕ) (Hbudget₁ aMax₁ R Hbudget A aMax M P : ℝ) : Prop :=
    let Y := JetIndex d J × I
    let raw := fun u => productJet J (a u)
    let op := fun v u => waveShear (productPerm d J (shift v)) (productJet J (poly u))
    let mask := fun v u => (Finset.univ (α := JetIndex d J)) ×ˢ except v u
    let e := ⌈M / (Real.log q / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log q / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^aMax₁ + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax₁ * ((sample.card:ℝ)+1)^c + 1))
    let costT := (2*(B₁:ℝ) + Hbudget₁ + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    ∃ T : Matrix Y Y F, ((1 - T).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    let corr := fun v => waveShear (productPerm d J (shift v)) T
    let archU := (2:ℝ)^aMax + c * (((sample.card:ℝ)+1)^c * ((2:ℝ)^aMax * ((sample.card:ℝ)+1)^c + 1))
    let costU := (B + Hbudget + Real.log ((sample.card.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let costLift := 2 * (e:ℝ) * Real.log q + Real.log (max 1 archLift)
    ∃ U : Matrix Y Y F, ∃ lift : W → S → Matrix Y Y F,
    let repl : W → S → Matrix Y Y (MvPolynomial V F) := fun v u => eraseRows (mask v u) (op v u) * (corr v).map (C : F →+* MvPolynomial V F) + (lift v u).map C
    let family : F → Prop := fun z => ∃ v u i j m₀, (repl v u i j).coeff m₀ = z
    (∀ v u i j, ∃ t : 𝓞 F, ((q^(2*e):ℕ):F) * lift v u i j = algebraMap (𝓞 F) F t) ∧
    ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (c:ℝ)) ∧
    (∀ v u, (lift v u).rank ≤ deleted + (1 - U).rank + (1 - T).rank) ∧
    (∀ v u, ((lift v u).rank : ℝ) * R^31 ≤ (deleted:ℝ) * R^31 + (Fintype.card Y : ℝ) * (4 * (c:ℝ))) ∧
    (∀ (τ : F →+* ℂ) u i j, ‖τ ((raw u * U) i j)‖ ≤ archU) ∧
    (∀ v (τ : F →+* ℂ) u i j m₀, ‖τ ((repl v u i j).coeff m₀)‖ ≤ archT + archLift) ∧
    jointEnvelope family (costT + costLift + Real.log 2) ∧
    jointEnvelope (fun z => (∃ u i j, (raw u * U) i j = z) ∨ family z)
      (costU + (costT + costLift + Real.log 2)) ∧

    (∀ v u i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P)) (σ v ((raw u * U) i j))
      (eval (x v) (MvPolynomial.map (σ v) (chartSubstitution row col scale idx (repl v u i j))))) ∧
    ∀ {L : Type} [Field L] [NumberField L] [Algebra L F] [IsScalarTower ℚ L F]
      (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
      {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S),
      Q484.Signed.Direct.TrimmedSample (Base := L) row col r marks H₀ N radius digits K σ x
        (fun v u => (repl v u).map (chartSubstitution row col scale idx)) (fun u => raw u * U) 1
        (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P
theorem chosen_odd_geometry {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [Algebra K ℂ] [Field F] [NumberField F] [Algebra K F]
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
    (Q : vectorPoints E T F) {S : Type} [Fintype S] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [prime : Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (J : ℕ) [Nonempty (JetIndex l J)] :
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
    (sample : Finset (FullGrid (Fin n ⊕ T) N)) (hs : sample.Nonempty) (sampleSize B c : ℕ) (hp : sampleSize^2 ≤ sample.card)
    (R : ℝ) (hr : 0 ≤ R) (hp' : R^31 ≤ (sampleSize:ℝ))
    (bad : FinitePlace F → Finset (FullGrid (Fin n ⊕ T) N)) (bad' : InfinitePlace F → Finset (FullGrid (Fin n ⊕ T) N))
    (hf : ∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (height : ℝ) (hh : 0 ≤ height) (hb : ballThreshold F + sample.card * height ≤ B * Real.log 2)
    (hrow : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ Zrow u i k = z) height)
    (finiteB : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ)
    (reg : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J →
      l (Zrow u i k) ≤ (2 : ℝ) ^ finiteB l)
    (reg' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J →
      ‖l.embedding (Zrow u i k)‖ ≤ (2 : ℝ) ^ aa l)
    (fee Hbudget : ℝ) (hA : 0 ≤ fee)
    (hcst : 1 + c * (((sample.card : ℝ)+1)^c * (((sample.card : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ fee)
    (hb₀ : ∀ w, 0 ≤ finiteB w) (haa : ∀ w, 0 ≤ aa w)
    (hbudget : ∀ p, coefficientCost p finiteB aa ≤ Hbudget)
    (hrate : ∀ v : ↥(primesOverFinset place (𝓞 F)), finiteB (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost p recvHeight (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax : ℝ) (hmax : ∀ v, aa v ≤ aMax)
    (B₁ : ℕ) (recv₁ : ℝ)
    (H₁ : ℝ) (hh₁ : 0 ≤ H₁) (hb₁ : ballThreshold F + sample.card * H₁ ≤ B₁ * Real.log 2)
    (b₁ : FinitePlace F → ℝ) (aa₁ : InfinitePlace F → ℝ)
    (hpoly : ∀ i, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m, (poly u i k).coeff m = z) H₁)
    (regPoly : ∀ (l : FinitePlace F) u i, i ∉ bad l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      l ((poly u i k).coeff m) ≤ (2 : ℝ) ^ b₁ l)
    (regPoly' : ∀ (l : InfinitePlace F) u i, i ∉ bad' l → ∀ k, (∑ j, k j) ≤ J → ∀ m,
      ‖l.embedding ((poly u i k).coeff m)‖ ≤ (2 : ℝ) ^ aa₁ l)
    (Hbudget₁ : ℝ)
    (hb₁₀ : ∀ w, 0 ≤ b₁ w) (haa₁ : ∀ w, 0 ≤ aa₁ w)
    (hbudget₁ : ∀ q, coefficientCost q b₁ aa₁ ≤ Hbudget₁)
    (hrate₁ : ∀ v : ↥(primesOverFinset place (𝓞 F)), b₁ (FinitePlace.mk (vPrime (NeZero.ne place) v)) ≤
        receivingCost p recv₁ (FinitePlace.mk (vPrime (NeZero.ne place) v)))
    (aMax₁ : ℝ) (hmax₁ : ∀ v, aa₁ v ≤ aMax₁)
    (hvR : 0 ≤ recvHeight)
    (hgood : (2:ℝ)^bits * (max 1 H)^d / δ^J * (1/δ)^J ≤ (2:ℝ)^recvHeight)
    (M : ℝ) (hP : 0 ≤ prec) (hM : 0 ≤ M)
    (hsize : max ((2 : ℝ)^B) ((2 : ℝ)^recvHeight * (sample.card.factorial : ℝ)^c) ≤ (2:ℝ)^M),

    ∀ (deleted : ℕ), (∀ w u, Fintype.card (JetIndex l J) * (except w u).card ≤ deleted) →
    ChosenOddResult J Kv embed row col scale idx point perm poly Zrow sample p B c deleted except B₁ Hbudget₁ aMax₁ R Hbudget fee aMax M prec := by
  intro W Kv embed φ iso σ compat z b row col scale idx point except q bits d hq hdeg
    hsmall hN hrp χ t weights prec hc zero add hd hd1 ht shift goodRows arg v hv hz hexp
    A weight Zrow poly perm recvHeight fw sample hs sampleSize B c hp R hr hp' bad bad'
    hf ha height hh hb hrow finiteB aa reg reg' fee Hbudget hA hcst hb₀ haa hbudget hrate
    aMax hmax B₁ recv₁ H₁ hh₁ hb₁ b₁ aa₁ hpoly regPoly regPoly' Hbudget₁ hb₁₀ haa₁ hbudget₁ hrate₁ aMax₁ hmax₁ hvR hgood M hP hM hsize deleted hbad
  have output := actual_tail_places ctrl hD τ e h label Q Kv embed φ iso σ compat z b
    row col scale idx point except q bits d J hq hdeg prime.out hsmall hN hrp χ t weights
    prec hc zero add hd hd1 ht shift goodRows hv hz hexp
  have goodBound := chosenGoodRows ctrl hD τ e h label Q Kv embed φ iso σ compat z b row col scale idx point except q bits d J hq hdeg prime.out hsmall hN hrp χ t weights zero add hd hd1 ht shift goodRows hv hz hexp
  exact chosen_odd_letters (I := FullGrid (Fin n ⊕ T) N) (d := l) (J := J) (F := F) (S := S) (V := Fin n ⊕ T) p place recvHeight fw sample hs sampleSize B c hp R hr hp'
    bad bad' hf ha height hh hb Zrow hrow finiteB aa reg reg' fee Hbudget hA hcst hb₀ haa
    hbudget hrate aMax hmax row col scale idx poly B₁ recv₁ H₁ hh₁ hb₁ b₁ aa₁ hpoly regPoly regPoly' Hbudget₁ hb₁₀ haa₁ hbudget₁ hrate₁ aMax₁ hmax₁ hvR prec M hP hM
    hsize point perm except deleted hbad output.1 (fun w u y hy j hj => (goodBound w u y hy j hj).trans hgood)
#print axioms chosen_odd_geometry
end Q484.ReceivingFull
