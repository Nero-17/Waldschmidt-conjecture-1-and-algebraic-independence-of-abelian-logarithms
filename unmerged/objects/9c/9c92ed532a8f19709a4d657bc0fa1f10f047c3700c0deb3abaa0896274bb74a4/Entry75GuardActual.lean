import Q484.SingleCrystal.StreamArchOpBound
import Q484.JointCrystal.Entry75GuardWave
import Q484.SingleCrystal.StreamTotalGain
import Q484.SingleCrystal.StreamArchSlice
import Q484.SingleCrystal.DyadicStreamNorm
import Q484.SingleCrystal.StreamReceivePrice
import Q484.SingleCrystal.WaveDyadic
open Q484.General Q484.Compression Q484.Upper
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 4000000
open Q484.HeightGrid Q484.Crystal Q484.Height
theorem dyadicGuardActual {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H rows N len : ℕ} (t m q : ℕ) {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Algebra Base F] (P radius β C D ε : ℝ)

    {X Z : Type} [Fintype X] [DecidableEq X]
    (letters : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (raw : Z → Matrix X X F) (y : ℝ)
    (digitsOf : Fin (rows*len) × Bool → ℤ → List Z)
    (shift : Fin (rows*len) × Bool → ℕ → ℤ)
    (weights : Fin (rows*len) × Bool → ℕ → F) (corr : Fin (rows*len) × Bool → Matrix X X F)
    (out : Matrix (sliceEndpoint H rows N len) X F)
    (input : Matrix X (sliceEndpoint H rows N len) F)
    (_L : L) (k₀ d₀ : ℕ) (receiving : Prop)
    (bits : ℕ)

    (A : Ideal (𝓞 F)) (ha : A ≠ ⊥)
    (hp : ∀ v z i j, gridIdealClear A (letters v z i j))
    (M : ℝ)
    (x : ∀ v, MarkParam I J → receiveField F prime place v)
    (pair : (∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw z i j)‖ ≤ (2:ℝ)^M) ∧
      (receiving → ∀ v z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (letters v z i j))))) :
    let p := k₀*(3*2^k₀)
    let d := (rows*len+2)*(p*d₀)
    let indices := waveIndices y
    let digits := fun r j => digitsOf r (shift r j)
    let s := primesOverFinset place (𝓞 F)
    let endpoint := Matrix.of fun (ab : sliceWords rows len × sliceEndpoint H rows N len) (j : sliceEndpoint H rows N len) => sliceK (rawOps raw digits weights corr indices) word out input (ab.1,ab.2,j)
    let term := fun (v : ↥s) => sliceMatrix (rawPoly (letters v) digits weights corr indices) word (out.map MvPolynomial.C) (input.map MvPolynomial.C)
    let D₂ := Ideal.span {(↑((2:ℕ)^bits) : 𝓞 F)}
    ∀ (hwden : ∀ r j, IdealClears D₂ (weights r j))
      (hcden : ∀ r i j, IdealClears (D₂^2) (corr r i j))
      (hoden : ∀ i j, IdealClears D₂ (out i j))
      (hiden : ∀ i j, IdealClears D₂ (input i j))
      (hlen : ∀ r j, j ∈ indices → (digits r j).length ≤ p)
      (hl : ∀ w : sliceWords rows len, (word w).length ≤ rows*len)
      (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
      (clear : ∀ i j, IdealClears G (endpoint i j))
      (hq : (q:ℝ) ≤ P)
      (hB : ((bits:ℝ) + max (bits:ℝ) M * (p+1)) * (((rows*len:ℕ):ℝ)+2) * (1+t) ≤ 28*P)
      (denom : Ideal (𝓞 F)) (logCost fieldCost : ℝ)
      (hdenom : normalizedLogNorm denom ≤ logCost * Real.log 2)
      (norm : normalizedLogNorm G = 2 * (bits * Real.log 2) +
          ((rows*len:ℕ):ℝ) * (2 * (bits * Real.log 2) + normalizedLogNorm denom))
      (hf : Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) ≤ fieldCost)
      (hprec : Real.logb 2 prime * (1 + (finrank ℚ Base:ℝ) * (fieldCost + 2*q +
        (t:ℝ)*(2*bits + ((rows*len:ℕ):ℝ)*(2*bits + logCost) + 1 + fieldCost))) ≤ P)
    (ht : 0 < t) (hp' : 0 < P) (hr : 2 ≤ radius)
    (hsmall : radius ^ (-C) * (finrank ℚ L : ℝ) < 2)
    (fw : Q484.Local.complexBallApproximation F)
    {k e : ℕ} {bound : ℝ} (hm : 0 < m) (hL : bound ≤ (m : ℝ))
    (hfield : (finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ bound * ((m ^ k : ℕ) : ℝ) ^ e)
    (hbudget : ((2 * (k * e + 1) : ℕ) : ℝ) * Real.logb 2 (m : ℝ) + q +
      t * (2 * (bits:ℝ) + ((rows*len:ℕ):ℝ) * (2*bits + p*(normalizedLogNorm A / Real.log 2))) ≤ P * radius ^ (β - 1))
    (w : ℕ) (size : ℝ) (hsz : 1 ≤ size) (hrank : (finrank ℚ F : ℝ) ≤ 2^size)
    (hw : Fintype.card (sliceData H rows N len) ≤ 2^w)
    (hbits : 3 * ((rows*len : ℕ) : ℝ) + 2 * w ≤ size)
    (U M₀ T rank : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hdeg : ∀ v z i j, (letters v z i j).totalDegree ≤ d₀)
    (hrow : ∀ v (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (letters v z i j) ≤ mass)
    (whole : WholeHeight bits U M₀ T rank weights corr out input)
    (hX : let B := (1 + (Fintype.card X:ℝ)*mass)^p * (max 1 ((t*d+1:ℕ):ℝ))^(p*d₀)
      (Fintype.card X:ℝ)^(rows*len+1) * (2^M₀ + 2 / (2:ℝ)^bits)^2 *
        (((waveIndices y).card:ℝ) * ((1 + 2 / (2:ℝ)^bits) * B) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits) * (2^(2*U+2*M₀+T+1) + 2 / (2:ℝ)^bits))^(rows*len) + 1 ≤ 2^size)
    (heps : ε ≤ (2:ℝ)^(-(P * radius^D)))
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (hqpos : 0 < q),
    DyadicWaveData prime place t m q s P radius β C D ε (streamLetters s letters) raw y digitsOf shift weights corr out input _L k₀ d₀ receiving bits := by
  intro p d indices digits s endpoint term D₂ hwden hcden hoden hiden hlen hl G hG clear hq hB denom logCost fieldCost hdenom norm hf hprec ht hp' hr hsmall fw k e bound hm hL hfield hbudget w size hsz hrank hw hbits U M₀ T rank mass hmass hdeg hrow whole hX heps hcost hqpos
  have gain := streamTotalGain prime place bits (rows*len) t q P logCost fieldCost denom G hdenom norm hf hprec
  refine dyadicGuardWave prime place t m q P radius β C D ε letters raw y digitsOf shift weights corr out input _L k₀ d₀ receiving bits A ha hp M x pair hwden hcden hoden hiden hlen hl G hG clear hq hB gain ht hp' hr hsmall fw hm hL hfield hbudget w size hsz hrank hw hbits ?_ heps hcost hqpos
  intro v node τ
  have boundV := streamLetters_mass s letters hdeg hrow v.val v.property
  rw [streamLetters_apply] at boundV
  exact (streamArchOpBound (letters v) y digitsOf shift hmass boundV hlen whole node τ).trans hX

#print axioms dyadicGuardActual
end Q484.SingleCrystal
