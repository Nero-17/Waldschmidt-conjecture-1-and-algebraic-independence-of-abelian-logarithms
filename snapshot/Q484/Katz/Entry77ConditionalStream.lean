import Q484.SingleCrystal.DyadicStreamPrincipal
import Q484.Katz.Entry77Dyadic
open Q484.General Q484.Compression Q484.Upper
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 4000000
open Q484.HeightGrid Q484.Crystal Q484.Height
theorem conditionalStreamWave {Base : Type} [Field Base] [NumberField Base]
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
    (rawBound : ∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw z i j)‖ ≤ (2:ℝ)^M)
    (pair : receiving → ∀ v z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (letters v z i j)))) :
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
      (hgain : Real.logb 2 (finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (finrank ℚ F:ℝ) +
      2*q + (t:ℝ)*((Real.logb 2 (Ideal.absNorm G:ℝ)+(finrank ℚ F:ℝ)+Real.logb 2 |(NumberField.discr F:ℝ)|)/(finrank ℚ F:ℝ)) ≤
      (P/Real.logb 2 prime -1)*Real.logb 2 (Ideal.absNorm place:ℝ)/(finrank ℚ Base:ℝ))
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
    (hX : ∀ v : ↥s, ∀ i : MarkParam I J → Fin (t*d+1), ∀ τ : F →ₐ[ℚ] ℂ,
      ‖(fun ab : (sliceWords rows len × sliceEndpoint H rows N len) × sliceEndpoint H rows N len =>
        τ (eval (fun a => ((i a).val : F)) (term v ab.1 ab.2)))‖ + 1 ≤ 2^size)
    (heps : ε ≤ (2:ℝ)^(-(P * radius^D)))
    (hcost : size + 3 * t * size ≤ P * radius^(β-1))
    (hqpos : 0 < q),
    DyadicWaveData prime place t m q s P radius β C D ε (streamLetters s letters) raw y digitsOf shift weights corr out input _L k₀ d₀ receiving bits := by
  intro p d indices digits s endpoint term D₂ hwden hcden hoden hiden hlen hl G hG clear hq hB hgain ht hp' hr hsmall fw k e bound hm hL hfield hbudget w size hsz hrank hw hbits hX heps hcost hqpos target build
  obtain ⟨hc,hq',den,hd,integ,gain⟩ := streamReceivePrice prime place bits p (rows*len) t q M P G hG hq hB hgain
  obtain ⟨hgt,norm⟩ := streamSliceNorm A ha bits p (rows*len)
  refine build rfl x (max ((2:ℝ)^bits) ((2:ℝ)^M)) (le_max_left _ _)
    (fun v z i j => (rawBound v z i j).trans (le_max_right _ _))
    (fun hrx => (streamLetters_pair s letters (fun v => algebraMap F (receiveField F prime place v)) x raw M P bits (pair hrx)).2.2) P (29*P) hc hq' ht _ hp' hr hsmall le_rfl fw hm hL hfield _ hgt ?_ ?_ w size hsz hrank hw hbits ?_ heps hcost hp'.le den hd (fun i j => integ _ (clear i j)) gain hqpos
  · intro v hv i u j
    dsimp only
    rw [show streamLetters s letters v = letters ⟨v,hv⟩ from streamLetters_apply s letters ⟨v,hv⟩]
    exact (streamSliceClear (hp ⟨v,hv⟩) hlen hwden hcden hoden hiden hl u j).eval_node i
  · rw [norm]
    exact hbudget
  · intro v hv i τ
    dsimp only
    rw [show streamLetters s letters v = letters ⟨v,hv⟩ from streamLetters_apply s letters ⟨v,hv⟩]
    exact hX ⟨v,hv⟩ i τ

#print axioms conditionalStreamWave
end Q484.SingleCrystal

open Q484.General Q484.Compression Q484.Upper
open Q484.ExtensionsFull
set_option maxRecDepth 8192
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Module Q484.Readout Q484.Smooth
open scoped Classical
open Q484.Division IsDedekindDomain Q484.Criterion NumberField MvPolynomial Q484.Spectral Q484.Tensor

set_option maxHeartbeats 4000000
open Q484.HeightGrid Q484.Crystal Q484.Height
theorem conditionalStreamActual {Base : Type} [Field Base] [NumberField Base]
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
    (rawBound : ∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw z i j)‖ ≤ (2:ℝ)^M)
    (pair : receiving → ∀ v z i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*P))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (x v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (letters v z i j)))) :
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
  refine conditionalStreamWave prime place t m q P radius β C D ε letters raw y digitsOf shift weights corr out input _L k₀ d₀ receiving bits A ha hp M x rawBound pair hwden hcden hoden hiden hlen hl G hG clear hq hB gain ht hp' hr hsmall fw hm hL hfield hbudget w size hsz hrank hw hbits ?_ heps hcost hqpos
  intro v node τ
  have boundV := streamLetters_mass s letters hdeg hrow v.val v.property
  rw [streamLetters_apply] at boundV
  exact (streamArchOpBound (letters v) y digitsOf shift hmass boundV hlen whole node τ).trans hX

#print axioms conditionalStreamActual
end Q484.SingleCrystal

open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
theorem conditionalStreamEndpoint {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (q precision : ℕ)
    (receiving : Prop)
     {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {H m N s : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (scale : ℝ) (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hd : budget ≤ 2^(2^(auxU k precision):ℕ))


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    (polyL : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (d₀ : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hdeg : ∀ v l i j, (polyL v l i j).totalDegree ≤ d₀)
    (hrow : ∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (polyL v l i j) ≤ mass) :
    ∀     {m₂ bits₀ M T rank : ℕ}

    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (r₁ : ℕ) (x bound₀ B₁ b₁ gap large : ℝ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (fiber : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ (node : MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (streamLetters (primesOverFinset place (𝓞 F)) polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode J Copies I (auxU k precision) r₁ x bound₀ B₁ b₁ gap)
    (hlarge : 1 ≤ large) (hgap : 0 ≤ gap) (hb₁ : b₁ + gap ≤ large) 
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hcost : rank ≤ r₁)
    (ε : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

    (hρ : ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*(((auxU k precision):ℝ)^500)⁻¹⌋₊ ≤ ρ)
    [NeZero N] [Nonempty (sliceData H m N s)] {Rows Cols : Type}
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    (emb : F →ₐ[ℚ] ℂ) (ii : F) (hii : emb ii = Complex.I)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin N) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
    {b : ℝ}
    (hda : D * A = 1)
    (hA : ∀ i k, ‖A i k‖ ≤ b) (hdA' : ∀ i k, ‖D i k‖ ≤ b)

    (principal : Fin (m*s) × Bool → ℤ → Matrix X X ℂ)
    {logCost entryCost : ℝ} (raw : Ξ → Matrix X X F)
    (size : Nonempty (WordSize (n := m) (l := s) x raw digitsOf logCost entryCost)),
    ∀ {tol errorRank : ℝ} {power : ℕ}
    (hE : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤ errorRank)
    (he : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (((digitsOf t shift).map raw).prod i j)‖ ≤ tol)
    (hM : (N : ℝ)^m * b ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (tol + (2 / (2 : ℝ)^bits₀) * entryCost) ≤ 1 / 2^(power+1))
    (hsize : ((waveIndices x).card : ℝ) * (tol + entryCost) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
          (waveIndices x).card * errorRank ≤ rank)
    (hrd : rank ≤ 2^(auxU k precision)) (hbits : power+(auxU k precision)+(2*(auxU k precision)+2*M+T+1)+4 ≤ bits₀)
    (hdim : Fintype.card X ≤ 2^((auxU k precision)/2)) (hn : m*s+1 ≤ (auxU k precision))
    (hU : 1024 ≤ (auxU k precision)) (hm : (auxU k precision)^400 ≤ 2*(auxU k precision)+2*M+1) (hp : (2*(auxU k precision)+2*M+1)*(auxU k precision)^3 ≤ power)
    (hx : 0 ≤ x) (hx' : ((auxU k precision):ℝ)^1203 ≤ x^3),
    let opBound := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 ((((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1:ℕ):ℝ))^(k*(3*2^k)*d₀)
    let dim := Fintype.card X
    let loss := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * large)^(k * (3 * 2^k)) * gap))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * opBound) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + loss) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      ((Fintype.card J:ℝ) * B₁)^(k * (3 * 2^k)))
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*(smoothR precision)^c
    ∀ (hnum :
    ((dim : ℝ) * bound₀ + 1)^2 * R + coreBound ≤ budget ∧
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * loss ≤ ε ∧



    Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    Fintype.card (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ≤ 2^((auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (primesOverFinset place (𝓞 F)).card ≤ precision^E₀ ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (ideal : Ideal (𝓞 F)) (ha : ideal ≠ ⊥)
    (hc : ∀ v z i j, gridIdealClear ideal (polyL v z i j))
    (localM : ℝ)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (rawBound : ∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw z i j)‖ ≤ (2:ℝ)^localM)
    (pair : receiving → ∀ v z i j, localPair ((2:ℝ)^localM) ((2:ℝ)^(-40*scale))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (polyL v z i j))))
    (hq : (q:ℝ) ≤ scale)
    (hprice : ((bits₀:ℝ) + max (bits₀:ℝ) localM * (((k*(3*2^k):ℕ):ℝ)+1)) * ((bits:ℝ)+2) * (1+((auxU k precision)^100:ℕ)) ≤ 28*scale)
    (fieldCost : ℝ)
    (hf : Real.logb 2 (Module.finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (Module.finrank ℚ F:ℝ) ≤ fieldCost)
    (hprec : Real.logb 2 prime * (1 + (Module.finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      (((auxU k precision)^100:ℕ):ℝ)*(2*bits₀ + (bits:ℝ)*(2*bits₀ + logCost) + 1 + fieldCost))) ≤ scale)
    (hpos : 0 < scale) (hr : 2 ≤ (smoothR precision))
    (hminor : (smoothR precision) ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (fw : Q484.Local.complexBallApproximation F)
    {a b : ℕ} {fieldBound : ℝ} (hm₀ : 0 < precision) (hL : fieldBound ≤ (precision : ℝ))
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ a : ℕ) : ℝ) ^ b)
    (hden : ((2 * (a * b + 1) : ℕ) : ℝ) * Real.logb 2 (precision : ℝ) + q +
      ((auxU k precision)^100:ℕ) * (2 * (bits₀:ℝ) + (bits:ℝ) * (2*bits₀ + ((k*(3*2^k):ℕ):ℝ)*(normalizedLogNorm ideal / Real.log 2))) ≤ scale * (smoothR precision) ^ (β - 1))
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : width ≤ 2^w₁) (hbt : 3 * (bits : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz)
    (heps : ε ≤ (2:ℝ)^(-(scale * (smoothR precision)^δ)))
    (hcost' : sz + 3 * ((auxU k precision)^100:ℕ) * sz ≤ scale * (smoothR precision)^(β-1))
    (hqpos : 0 < q),
    DyadicEndpointInput prime place k e E₀ L₀ w bound β γ δ c q precision receiving := by
  let U := auxU k precision
  let t := U^100
  let radius := smoothR precision
  intro m₂ bits₀ M T rank
  intro encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost
    ε herr hb₀ hB₁ hρ _ _ Rows Cols _ _ _ _ emb ii hii rowEquiv f A D b hda hA hdA'
    principal logCost entryCost raw size tol errorRank power hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx'
  intro opBound dim loss R coreBound bits width family height hnum A₁ ha hc localM pt rawBound pair hq hprice fieldCost hf hprec hpos hr hminor fw a₁ b₁' bound' hm₀ hL hfield hden w₁ sz hsz hfk hw₁ hbt hX heps hcost' hqpos target build
  let n := t*((m*s+2)*(k*(3*2^k)*d₀))+1
  let places := primesOverFinset place (𝓞 F)
  refine build (H:=H) (m:=m) (N:=N) (s:=s) (n:=n) (ι:=MarkParam I₁ J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag places scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd
    (streamLetters places polyL) d₀ mass hmass (streamLetters_mass places polyL hdeg hrow) encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost
    ε herr hb₀ hB₁ hρ emb ii hii rowEquiv f A D hda hA hdA'
    principal raw size hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx' ?_
  intro denom hdenom hlog shift weight corr out input tensor hshift hrk hwden hcden hoden hiden whole happrox
    totalDen ht hnorm hclear hall coeffMass d P poly term op dim' loss' R' coreBound'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hnum
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,rfl,?_⟩
  refine conditionalStreamActual prime place t precision q scale radius β γ δ ε polyL raw x digitsOf shift weight corr out input imag k d₀ receiving bits₀ A₁ ha hc localM pt rawBound pair hwden hcden hoden hiden ?_ (fun z => (word_length z).le) totalDen ht (fun i j => hclear (i.1,i.2,j)) hq hprice denom logCost fieldCost hlog hnorm hf hprec ?_ hpos hr hminor fw hm₀ hL hfield hden w₁ sz hsz hfk hw₁ hbt U M T rank mass hmass hdeg hrow whole hX heps hcost' hqpos
  · intro z j hj
    obtain ⟨d,heq⟩ := hrep z _ (hshift z j hj)
    simpa only [heq,List.length_map,digitLetters_length] using (le_refl (k*(3*2^k)))
  · exact pow_pos (lt_of_lt_of_le (show 0 < (1024:ℕ) by decide) hU) _

#print axioms conditionalStreamEndpoint
end Q484.SingleCrystal

open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.Katz
open Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull

def Entry77ConditionalStream {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (q precision : ℕ) (receiving : Prop) : Prop :=
  ∀ target : Prop, (
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
     {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (scale : ℝ) (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hd : budget ≤ 2^(2^(auxU k precision):ℕ))


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    (polyL : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (d₀ : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hdeg : ∀ v l i j, (polyL v l i j).totalDegree ≤ d₀)
    (hrow : ∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (polyL v l i j) ≤ mass),
    ∀     {m₂ : ℕ} (W logCost : ℝ),
    let M := gridM (auxU k precision) ⌊W⌋₊
    let T := gridT (auxU k precision) ⌈logCost⌉₊
    let bits₀ := gridBits (auxU k precision) ⌊W⌋₊ ⌈logCost⌉₊
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR precision^10)
    ∀

    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (r₁ : ℕ) (bound₀ B₁ b₁ gap large : ℝ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (fiber : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ (node : MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (streamLetters (primesOverFinset place (𝓞 F)) polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode J Copies I (auxU k precision) r₁ x bound₀ B₁ b₁ gap)
    (hlarge : 1 ≤ large) (hgap : 0 ≤ gap) (hb₁ : b₁ + gap ≤ large) 
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hcost : rank ≤ r₁)
    (ε : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

    (hρ : ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*(((auxU k precision):ℝ)^500)⁻¹⌋₊ ≤ ρ)
    [NeZero N]  {Rows Cols : Type}
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    (emb : F →ₐ[ℚ] ℂ)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin N) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
    (hda : D * A = 1)
    (hA : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) (hdA : ∀ i j, ‖D i j‖ ≤ (2:ℝ)^W)
    (hW : 0 ≤ W) (hH : 0 < H) (hmp : 0 < m)
    (hdim : Fintype.card X ≤ 2^((auxU k precision)/2)) (hn : m*s+1 ≤ auxU k precision)
    (principal : Fin (m*s) × Bool → ℤ → Matrix X X ℂ)
    (raw : Ξ → Matrix X X F)
    (hE : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤ (Fintype.card X:ℝ) / smoothR precision^10)
    (he : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (((digitsOf t shift).map raw).prod i j)‖ ≤ 1 / (2:ℝ)^(gridP (auxU k precision) ⌊W⌋₊ + auxU k precision + 2))
    (size : WordSize (n := m) (l := s) x raw digitsOf logCost ((2:ℝ)^logCost)),
    let opBound := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 ((((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1:ℕ):ℝ))^(k*(3*2^k)*d₀)
    let dim := Fintype.card X
    let loss := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * large)^(k * (3 * 2^k)) * gap))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * opBound) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + loss) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      ((Fintype.card J:ℝ) * B₁)^(k * (3 * 2^k)))
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*(smoothR precision)^c
    ∀ (hnum :
    ((dim : ℝ) * bound₀ + 1)^2 * R + coreBound ≤ budget ∧
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * loss ≤ ε ∧



    Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    Fintype.card (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ≤ 2^((auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (primesOverFinset place (𝓞 F)).card ≤ precision^E₀ ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (ideal : Ideal (𝓞 F)) (ha : ideal ≠ ⊥)
    (hc : ∀ v z i j, gridIdealClear ideal (polyL v z i j))
    (localM : ℝ)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (rawBound : ∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw z i j)‖ ≤ (2:ℝ)^localM)
    (pair : receiving → ∀ v z i j, localPair ((2:ℝ)^localM) ((2:ℝ)^(-40*scale))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (polyL v z i j))))
    (hq : (q:ℝ) ≤ scale)
    (hprice : ((bits₀:ℝ) + max (bits₀:ℝ) localM * (((k*(3*2^k):ℕ):ℝ)+1)) * ((bits:ℝ)+2) * (1+((auxU k precision)^100:ℕ)) ≤ 28*scale)
    (fieldCost : ℝ)
    (hf : Real.logb 2 (Module.finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (Module.finrank ℚ F:ℝ) ≤ fieldCost)
    (hprec : Real.logb 2 prime * (1 + (Module.finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      (((auxU k precision)^100:ℕ):ℝ)*(2*bits₀ + (bits:ℝ)*(2*bits₀ + logCost) + 1 + fieldCost))) ≤ scale)
    (hpos : 0 < scale) (hr : 2 ≤ (smoothR precision))
    (hminor : (smoothR precision) ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (fw : Q484.Local.complexBallApproximation F)
    {a b : ℕ} {fieldBound : ℝ} (hm₀ : 0 < precision) (hL : fieldBound ≤ (precision : ℝ))
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ a : ℕ) : ℝ) ^ b)
    (hden : ((2 * (a * b + 1) : ℕ) : ℝ) * Real.logb 2 (precision : ℝ) + q +
      ((auxU k precision)^100:ℕ) * (2 * (bits₀:ℝ) + (bits:ℝ) * (2*bits₀ + ((k*(3*2^k):ℕ):ℝ)*(normalizedLogNorm ideal / Real.log 2))) ≤ scale * (smoothR precision) ^ (β - 1))
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : width ≤ 2^w₁) (hbt : 3 * (bits : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz)
    (heps : ε ≤ (2:ℝ)^(-(scale * (smoothR precision)^δ)))
    (hcost' : sz + 3 * ((auxU k precision)^100:ℕ) * sz ≤ scale * (smoothR precision)^(β-1))
    (hqpos : 0 < q),
    target) → target

theorem entry77ConditionalStream {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) :
    ∀ᶠ a in atTop,
    let precision := seq a
    ∀ (q : ℕ) (receiving : Prop), Entry77ConditionalStream prime place k e E₀ L₀ w bound β γ δ c q precision receiving →
      DyadicEndpointInput prime place k e E₀ L₀ w bound β γ δ c q precision receiving := by

  filter_upwards [dyadicPrincipal paper hk] with a h
  intro precision q receiving src
  apply src
  intro s N x F L _ _ _ _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ scale hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack budget hC hbudget hd
  intro X Ξ _ _ polyL d₀ mass hmass hdeg hrow m₂ W logCost M T bits₀ rank
  intro encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal raw hE he size
  obtain ⟨ii,hii,ne,hsize,hE',he',hM,hsmall,hsize',hrank,hrd,hbits,hdim',hn',hU,hm,hp,hx,hx',_,_⟩ :=
    h emb imag himag rowEquiv f A D (W:=W) (budget:=logCost) hda hA hdA hW hH hmp hdim hn principal raw digitsOf hE he size
  letI : Nonempty (sliceData H m N s) := ne
  exact conditionalStreamEndpoint prime place k e E₀ L₀ w bound β γ δ c q precision receiving
    (H:=H) (m:=m) (N:=N) (s:=s) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd polyL d₀ mass hmass hdeg hrow
    (m₂:=m₂) (bits₀:=bits₀) (M:=M) (T:=T) (rank:=rank) encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ emb ii hii rowEquiv f A D hda hA hdA principal (logCost:=logCost) (entryCost:=((2:ℝ)^logCost)) raw hsize hE' he' hM hsmall hsize' hrank hrd hbits hdim' hn' hU hm hp hx hx'


#print axioms entry77ConditionalStream
end Q484.Katz



