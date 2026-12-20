import Q484.SignedFull.ActualRightLiftIntegral
import Q484.SignedFull.SampleIntegral
import Q484.SignedFull.TwoPlaceSample
namespace Q484.Signed
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare
open Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {m s H N : ℕ}
    {X : Type} [Fintype X] [DecidableEq X] {Ξ W : Type}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {x : ℝ}
    {Z : Ξ → Matrix X X K} {digits : Fin (m*s) × Bool → ℤ → List Ξ}

open Q484.Height Q484.Crystal Q484.Readout
open Q484.CompareFull
open Q484.Local Q484.Mixed IsDedekindDomain
open scoped NumberField
theorem cm_lifted_integral [Nonempty X] {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    {V : Type} (n₀ : ℕ) (idx : V → Option (MarkIndex I J))
    (ℓ : ℕ) [Fact ℓ.Prime] (Fields : W → Type)
    [∀ v, NormedField (Fields v)] [∀ v, IsUltrametricDist (Fields v)]
    [∀ v, NormedAlgebra ℚ_[ℓ] (Fields v)]
    (emb : ∀ v, K →+* Fields v) (points : ∀ v, MarkParam I J → Fields v)
    (prime : W → HeightOneSpectrum (𝓞 K))
    (compat : ∀ v a, ‖emb v a‖ ≤ 1 → (prime v).valuation K a ≤ 1)
    (dense : ∀ v, DenseRange (emb v)) (fw : complexBallApproximation K)
    (op : W → Ξ → Matrix X X (MvPolynomial V K))
    (A : Ξ → Matrix X X K) (R : Matrix X X K) (adjust : W → Matrix X X K)
    (star : ∀ v, Ξ → Matrix X X (Fields v)) (deleted : ℕ)
    (height precision : ℝ) (hH : 0 ≤ height) (hP : 0 ≤ precision)
    (hu : ∀ v z, ((A z).map (emb v) - star v z).rank ≤ deleted)
    (hL : ∀ v z i j, ‖emb v ((A z * R) i j)‖ ≤ (2:ℝ)^height) :
    let D := fun v z => (op v z).map (fun f => eval (points v)
      (MvPolynomial.map (emb v) (chartSubstitution row col n₀ idx f)))
    let E := fun v z => (A z * R).map (emb v) - star v z + D v z * (1 - (adjust v).map (emb v))
    let e := ⌈height / (Real.log ℓ / Real.log 2)⌉₊
    let bits := 2 * e + ⌈40 * precision / (Real.log ℓ / Real.log 2)⌉₊ + 1
    (∀ v z i j, ‖star v z i j - D v z i j‖ ≤ (2:ℝ)^(-40*precision)) →
    (∀ v z i j, ‖(D v z * (adjust v).map (emb v)) i j‖ ≤ (2:ℝ)^height) →
    ∃ lift : W → Ξ → Matrix X X K,
      (∀ v z i j, ∃ t : 𝓞 K, ((ℓ^(2*e):ℕ):K) * lift v z i j = algebraMap (𝓞 K) K t) ∧
      jointEnvelope (K := K) (fun t => ∃ v z i j, lift v z i j = t)
        (2 * (e:ℝ) * Real.log ℓ + Real.log (max 1 ((Fintype.card X : ℝ) *
          (Real.exp (ballThreshold K) * (ℓ:ℝ)^bits / (ℓ:ℝ)^e)^2))) ∧
      (∀ v z, (lift v z).rank ≤ (E v z).rank ∧
        (E v z).rank ≤ deleted + (1 - R).rank + (1 - adjust v).rank) ∧
      (∀ v z i j, ‖E v z i j - emb v (lift v z i j)‖ ≤ (2:ℝ)^(-40*precision)) ∧
      ∀ place : W,
    let letters := op place
    let corr := adjust place
    let σ := emb place
    let point := points place
    let actual := fun z => A z * R
    let rc := (1-corr).rank
    let rl := deleted + (1-R).rank + rc
    let Dp₀ := (2:ℝ)^height
    let δp := (2:ℝ)^(-40*precision)
    ∀ {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {Z : Ξ → Matrix X X K}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    {ρ cost : ℝ} {b₀ steps : ℕ}
    {fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop}
    (priced : orbitGoal τ g x digits (stationPrice ρ cost fit) X Z H b₀ N steps)
    (hsite : ∀ q, (letters q).map (eval (fun j => (signedSite row col n₀ idx i j : K))) = Z q)
    (scale : K)
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)

    {p : ℕ} {Bp Rp : ℝ} (hBp : 0 ≤ Bp)
    (hwp : ∀ t j, j ∈ waveIndices x → ‖σ (w t j)‖ ≤ Bp)
    (hcp : ∀ t i j, ‖σ (c t i j)‖ ≤ Bp * Dp₀^(p+1))
    (hlp : ∀ t z, (digits t z).length ≤ p)
    (hBD : 1 ≤ Bp*Dp₀^(p+1)) (hα : ‖σ scale‖ ≤ Rp)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ Bp*Dp₀^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ Bp*Dp₀^(p+1)),
    let base := entryBasis (Ξ := Ξ) (X := X) (F := K)
    let matrix : Ξ → Matrix X X (MvPolynomial V K) := fun q => letters q * corr.map (C : K →+* MvPolynomial V K) + (lift place q).map C
    let raw := fun q (j : X × X) => matrix q j.1 j.2
    let S : Finset (X × X) := Finset.univ
    let b := ⌊((H*N^b₀ : ℕ):ℝ) / ρ^3⌋₊ + rc + rl
    let coef := fun q j => chartSubstitution row col n₀ idx (raw q j)
    let node := fun j => gridNode K (i j)
    let op := sampledOps (weightedLetters base coef S) digits u
    let poly := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial (MarkParam I J) K) • op t j) + (c t).map C
    let P := fun l k b => C scale * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    let rawOp := sampledOps (weightedLetters base raw S) digits u
    let ops := fun t => (∑ j ∈ waveIndices x, (C (w t j) : MvPolynomial V K) • rawOp t j) + (c t).map C
    let shift := fun l k => (C scale : MvPolynomial V K) * Q484.Tensor.sliceMatrix ops word
      ((directionEndpoint r out).map C) (input.map C) l k
    let Mp := fun t => (∑ j ∈ waveIndices x, w t j • ((digits t (u t j)).map actual).prod) + c t
    (∀ {dop dw dc dout din dα : ℕ},
      (∀ z i j, clearsGrid dop ((letters z * corr.map (C : K →+* MvPolynomial V K)) i j)) →
      (∀ t j, j ∈ waveIndices x → ∃ z : 𝓞 K, (dw : K) * w t j = algebraMap (𝓞 K) K z) →
      (∀ t i j, ∃ z : 𝓞 K, (dc : K) * c t i j = algebraMap (𝓞 K) K z) →
      (∀ i j, ∃ z : 𝓞 K, (dout : K) * directionEndpoint r out i j = algebraMap (𝓞 K) K z) →
      (∀ i j, ∃ z : 𝓞 K, (din : K) * input i j = algebraMap (𝓞 K) K z) →
      (∃ z : 𝓞 K, (dα : K) * scale = algebraMap (𝓞 K) K z) →
      let den := sliceDenom dα dout (Nat.lcm (dw * (Nat.lcm dop (ℓ^(2*e)))^p) dc) din (m*s)
      ∀ l k, clearsGrid den (shift l k) ∧ clearsGrid den (chartSubstitution row col n₀ idx (shift l k))) ∧
    (∀ l k, chartWords r id (chartSubstitution row col n₀ idx (shift l k)) (P l k) = P l k ∧
      localPair (Rp*(Bp*Dp₀^(p+1))^(m*s+2)) (Rp*((Bp*(max δp δp*Dp₀^p))*(Bp*Dp₀^(p+1))^(m*s+1)))
        (σ (scale * Q484.Tensor.sliceMatrix Mp word (directionEndpoint r out) input l k))
        (eval point (MvPolynomial.map σ (chartSubstitution row col n₀ idx (shift l k))))) ∧
    ∃ v : OrbitLetters τ g x (sampledLetters base coef S node) digits,
    fit H b₀ N steps (Fintype.card v.A) (Fintype.card v.I) (Fintype.card v.H)
      v.U v.V v.digitSize v.digitError ∧ v.matrixSize = cost ∧
    ∀ (fee rank digits₀ : ℕ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hfee : len*b ≤ fee)
    (hpad : ∀ t z, digits t z = [] → Fintype.card ((v.H × v.A) × v.I) - Fintype.card X ≤ fee)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hU : 0 ≤ v.U) (hV : 0 ≤ v.V) (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ t j, j ∈ waveIndices x → ‖orbitEmbedding τ g (w t j)‖ ≤ B)
    (herr : (waveIndices x).card * B * ((max 1 (Fintype.card X : ℝ))^len * ((len+1 : ℕ) : ℝ) * v.digitSize^len * v.digitError) ≤ δ)
    (hsize : (waveIndices x).card * B * (max 1 |(Fintype.card v.H : ℝ) * v.matrixSize|)^len ≤ coreBound)
    (A D₀ E : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D₀)
    (hcoef : ∀ q d, d ∈ S → ‖orbitEmbedding τ g (eval node (coef q d))‖ ≤ A)
    (hunit : 1 ≤ D₀)
    (hc₀ : ∀ t i j, ‖orbitEmbedding τ g (c t i j)‖ ≤ E)
    (hact : (waveIndices x).card * (B * (max 1 ((Fintype.card X : ℝ) * (S.card * (A * D₀))))^len) + E + δ ≤ R)
    (hframe : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (frame mass scaleBound outBound inBound : ℝ)
    (hf : 0 ≤ frame)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k l‖ ≤ frame)
    (hy : ‖y‖ ≤ mass) (hs : ‖orbitEmbedding τ g scale‖ ≤ scaleBound)
    (hout : ∀ b l j, ‖orbitEmbedding τ g (out b l j)‖ ≤ outBound)
    (houtput : (Fintype.card (Word I J r) : ℝ) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * frame^(2*r) * mass * (scaleBound * outBound)) ≤ R)
    (hin : ∀ i j, ‖orbitEmbedding τ g (input i j)‖ ≤ inBound) (hinput : inBound ≤ R)
    (hbudget : (Fintype.card X : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance),
    RegisterModel v.H v.I H m N s (Fintype.card v.A) digits₀
      (rank + (waveIndices x).card * (fee + fee)) entryBound budget tolerance
      (Matrix.of fun l k => correctedSite row col r a (orbitEmbedding τ g) U n hn Ω hτ i
        (chartWords r id (chartSubstitution row col n₀ idx (shift l k)) (P l k)) y) := by
  intro D E e bits ht hc
  obtain ⟨lift,hden,hjoint,hr,he,_⟩ := actual_right_lift_integral row col n₀ idx ℓ Fields emb points prime compat
    dense fw op A R adjust star deleted height precision hH hP hu hL ht hc
  refine ⟨lift,hden,hjoint,hr,he,?_⟩
  intro place letters corr σ point actual rc rl Dp₀ δp τ g Z U n hn Ω hτ L i y ρ cost b₀ steps fit priced hsite scale out input w c u hwu p
    Bp Rp hBp hwp hcp hlp hBD hα ho hi
  have hs : δp ≤ Dp₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  intro base matrix raw S b coef node op' poly P rawOp ops shift Mp
  constructor
  · intro dop dw dc dout din dα hdop hdw hdc hdo hdi hda den l k
    exact sample_integral row col n₀ idx letters corr (lift place) digits u w c (waveIndices x)
      word (directionEndpoint r out) input scale hdop (hden place) hdw hdc hdo hdi hda hlp
      (n := m*s) (fun t => (word_length t).le) l k
  exact cm_two_place_sample row col r a U n hn Ω hτ i y n₀ idx priced letters corr (lift place)
    rc rl le_rfl (fun z => (hr place z).1.trans (hr place z).2) hsite scale out input w c u hwu
    σ (fun _ _ => IsUltrametricDist.norm_add_le_max _ _) point (star place) actual hBp
    (show 0 ≤ δp by unfold δp; positivity) hwp hcp (Real.one_le_rpow (by norm_num) hH) hlp hs hs
    (hL place) hBD hα ho hi (ht place) (he place)

#print axioms cm_lifted_integral
end
end Q484.Signed
