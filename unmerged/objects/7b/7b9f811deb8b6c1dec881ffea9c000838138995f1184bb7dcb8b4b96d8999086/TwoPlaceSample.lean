import Q484.SignedFull.PricedSampleRegister
import Q484.SignedFull.RightLiftSample
import Q484.SignedFull.MarkedFamilyExplicit
import Q484.SignedFull.RightSampleSite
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
theorem cm_two_place_sample {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ) (a : MarkIndex I J → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I J → Fin L) (y : MarkPower I J r)
    {V : Type} (n₀ : ℕ) (idx : V → Option (MarkIndex I J))
    {ρ cost : ℝ} {b₀ steps : ℕ}
    {fit : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ → Prop}
    (priced : orbitGoal τ g x digits (stationPrice ρ cost fit) X Z H b₀ N steps)
    (letters : Ξ → Matrix X X (MvPolynomial V K))
    (corr : Matrix X X K) (lift : Ξ → Matrix X X K)
    (rc rl : ℕ) (hrc : (1-corr).rank ≤ rc) (hrl : ∀ a, (lift a).rank ≤ rl)
    (hsite : ∀ q, (letters q).map (eval (fun j => (signedSite row col n₀ idx i j : K))) = Z q)
    (scale : K)
    (out : Word I J r → Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K)
    (w : Fin (m*s) × Bool → ℕ → K) (c : Fin (m*s) × Bool → Matrix X X K)
    (u : Fin (m*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices x → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊)

    {Kp : Type} [NormedField Kp] (σ : K →+* Kp)
    (ultra : ∀ a b : Kp, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (point : MarkParam I J → Kp) (Dstar : Ξ → Matrix X X Kp)
    (actual : Ξ → Matrix X X K)
    {p : ℕ} {Bp Dp₀ δp ε Rp : ℝ} (hBp : 0 ≤ Bp) (hdp : 0 ≤ δp)
    (hwp : ∀ t j, j ∈ waveIndices x → ‖σ (w t j)‖ ≤ Bp)
    (hcp : ∀ t i j, ‖σ (c t i j)‖ ≤ Bp * Dp₀^(p+1))
    (hDp : 1 ≤ Dp₀) (hlp : ∀ t z, (digits t z).length ≤ p)
    (hdD : δp ≤ Dp₀) (heD : ε ≤ Dp₀) (hL : ∀ z i j, ‖σ (actual z i j)‖ ≤ Dp₀)
    (hBD : 1 ≤ Bp*Dp₀^(p+1)) (hα : ‖σ scale‖ ≤ Rp)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ Bp*Dp₀^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ Bp*Dp₀^(p+1)) :
    let Dp := fun z => (letters z).map (fun q => eval point (MvPolynomial.map σ (chartSubstitution row col n₀ idx q)))
    let Ep := fun z => (actual z).map σ - Dstar z + Dp z * (1 - corr.map σ)
    (∀ z i j, ‖Dstar z i j - Dp z i j‖ ≤ δp) →
    (∀ z i j, ‖Ep z i j - σ (lift z i j)‖ ≤ ε) →
    let base := entryBasis (Ξ := Ξ) (X := X) (F := K)
    let matrix : Ξ → Matrix X X (MvPolynomial V K) := fun q => letters q * corr.map (C : K →+* MvPolynomial V K) + (lift q).map C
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
    (∀ l k, chartWords r id (chartSubstitution row col n₀ idx (shift l k)) (P l k) = P l k ∧
      localPair (Rp*(Bp*Dp₀^(p+1))^(m*s+2)) (Rp*((Bp*(max δp ε*Dp₀^p))*(Bp*Dp₀^(p+1))^(m*s+1)))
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
  intro Dp Ep hstar hlift base matrix raw S b coef node op poly P rawOp ops shift Mp
  constructor
  · intro l k
    exact right_lift_sample r row col n₀ idx σ ultra point letters corr lift Dstar actual digits
      u w c (waveIndices x) hBp hdp hwp hcp hDp hlp hdD heD hL word out input scale hBD hα
      (n := m*s) (fun t => (word_length t).le) ho hi l k hstar hlift
  · exact cm_priced_sample_register row col r a U n hn Ω hτ i y n₀ idx priced letters corr lift
      rc rl hrc hrl hsite scale out input w c u hu

#print axioms cm_two_place_sample
end
end Q484.Signed
