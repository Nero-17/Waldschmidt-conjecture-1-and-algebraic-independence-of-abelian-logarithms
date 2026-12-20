import Q484.SingleCrystal.DyadicStreamActual
import Q484.SingleCrystal.DyadicEndpointInput
import Q484.SingleCrystal.WaveEndpointInput
import Q484.SingleCrystal.DyadicWaveData
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 4600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
theorem dyadicStreamEndpoint {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (q precision : ℕ)
    (receiving : Prop) :
    let U := auxU k precision
    let radius := smoothR precision
    let t := U^100
    let r : ℕ := 2^U
    let B := (2:ℝ)^(precision^bound)
    ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {H m N s : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (scale : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ (U:ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ U)
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^r ≤ B)
    (hd : budget ≤ 2^r)


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    (polyL : ↥(primesOverFinset place (𝓞 F)) → Ξ → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (d₀ : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hdeg : ∀ v l i j, (polyL v l i j).totalDegree ≤ d₀)
    (hrow : ∀ v (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (polyL v l i j) ≤ mass),
    let places := primesOverFinset place (𝓞 F)
    let n := t*((m*s+2)*(k*(3*2^k)*d₀))+1
    ∀     {m₂ bits₀ M T rank : ℕ}

    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (r₁ : ℕ) (x bound₀ B₁ b₁ gap large : ℝ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (fiber : ∀ v ∈ places, ∀ (node : MarkParam I₁ J₁ → Fin n) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode J Copies I U r₁ x bound₀ B₁ b₁ gap)
    (hlarge : 1 ≤ large) (hgap : 0 ≤ gap) (hb₁ : b₁ + gap ≤ large) 
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hcost : rank ≤ r₁)
    (ε : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

    (hρ : ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ)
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
    let shifts := fun t j => ((digitsOf t j).map raw).prod
    ∀ {tol errorRank : ℝ} {power : ℕ}
    (hE : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤ errorRank)
    (he : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (shifts t shift i j)‖ ≤ tol)
    (hM : (N : ℝ)^m * b ≤ 2^M)
    (hsmall : ((waveIndices x).card : ℝ) * (tol + (2 / (2 : ℝ)^bits₀) * entryCost) ≤ 1 / 2^(power+1))
    (hsize : ((waveIndices x).card : ℝ) * (tol + entryCost) ≤ 2^T)
    (hrank : ∀ t : Fin (m*s) × Bool,
      H * ((8 * (1/x) * N + 4 * (2 : ℝ)^(waveBit t)) *
          (N : ℝ)^(m-1)) +
          (waveIndices x).card * errorRank ≤ rank)
    (hrd : rank ≤ 2^U) (hbits : power+U+(2*U+2*M+T+1)+4 ≤ bits₀)
    (hdim : Fintype.card X ≤ 2^(U/2)) (hn : m*s+1 ≤ U)
    (hU : 1024 ≤ U) (hm : U^400 ≤ 2*U+2*M+1) (hp : (2*U+2*M+1)*U^3 ≤ power)
    (hx : 0 ≤ x) (hx' : (U:ℝ)^1203 ≤ x^3),
    ∀ (hnum :
    (((Fintype.card X) : ℝ) * bound₀ + 1)^2 * ((((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 (n:ℝ))^(k*(3*2^k)*d₀))) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * ((Fintype.card X) * large)^(k * (3 * 2^k)) * gap)))) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)) + (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      ((Fintype.card J:ℝ) * B₁)^(k * (3 * 2^k)))) ≤ budget ∧
    ((Fintype.card X) : ℝ) * ((((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 (n:ℝ))^(k*(3*2^k)*d₀))) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * ((Fintype.card X) * large)^(k * (3 * 2^k)) * gap)))) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)) * (((Fintype.card X) : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * ((((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 (n:ℝ))^(k*(3*2^k)*d₀))) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * ((Fintype.card X) * large)^(k * (3 * 2^k)) * gap)))) +
      (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀))^(m*s)) * (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * ((Fintype.card X) * large)^(k * (3 * 2^k)) * gap))) ≤ ε ∧



    Nonempty (↥places × (MarkParam I₁ J₁ → Fin n) × (F →ₐ[L] ℂ)) ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s))))) *
          (2:ℝ)^((precision:ℝ)*radius^c)) ∧
    (m*s) ≤ U ∧ (Fintype.card (sliceData H m N s)) ≤ 2^U ∧ log (Fintype.card (sliceData H m N s)) / log 2 ≤ U ∧
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e ∧
     0 ≤ (planar.stations hs hu hsU).scale ∧ (planar.stations hs hu hsU).scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) ∧
    Fintype.card (↥places × (MarkParam I₁ J₁ → Fin n) × (F →ₐ[L] ℂ)) ≤ 2^(U^2) ∧
    (precision:ℝ) ≤ scale ∧ places.card ≤ precision^E₀ ∧ n ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (ideal : Ideal (𝓞 F)) (ha : ideal ≠ ⊥)
    (hc : ∀ v z i j, gridIdealClear ideal (polyL v z i j))
    (localM : ℝ)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (pair : ∀ v z i j, localPair ((2:ℝ)^localM) ((2:ℝ)^(-40*scale))
      (algebraMap F (receiveField F prime place v) (raw z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (polyL v z i j))))
    (hq : (q:ℝ) ≤ scale)
    (hprice : ((bits₀:ℝ) + max (bits₀:ℝ) localM * (((k*(3*2^k):ℕ):ℝ)+1)) * (((m*s:ℕ):ℝ)+2) * (1+t) ≤ 28*scale)
    (fieldCost : ℝ)
    (hf : Real.logb 2 (Module.finrank ℚ F:ℝ) + Real.logb 2 |(NumberField.discr F:ℝ)| / (Module.finrank ℚ F:ℝ) ≤ fieldCost)
    (hprec : Real.logb 2 prime * (1 + (Module.finrank ℚ Base:ℝ) * (fieldCost + 2*q +
      (t:ℝ)*(2*bits₀ + ((m*s:ℕ):ℝ)*(2*bits₀ + logCost) + 1 + fieldCost))) ≤ scale)
    (hpos : 0 < scale) (hr : 2 ≤ radius)
    (hminor : radius ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (fw : Q484.Local.complexBallApproximation F)
    {a b : ℕ} {fieldBound : ℝ} (hm₀ : 0 < precision) (hL : fieldBound ≤ (precision : ℝ))
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ a : ℕ) : ℝ) ^ b)
    (hden : ((2 * (a * b + 1) : ℕ) : ℝ) * Real.logb 2 (precision : ℝ) + q +
      t * (2 * (bits₀:ℝ) + ((m*s:ℕ):ℝ) * (2*bits₀ + ((k*(3*2^k):ℕ):ℝ)*(normalizedLogNorm ideal / Real.log 2))) ≤ scale * radius ^ (β - 1))
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : (Fintype.card (sliceData H m N s)) ≤ 2^w₁) (hbt : 3 * ((m*s:ℕ) : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^((m*s)+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * ((1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 (n:ℝ))^(k*(3*2^k)*d₀))) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits₀))^(m*s) + 1 ≤ 2^sz)
    (heps : ε ≤ (2:ℝ)^(-(scale * radius^δ)))
    (hcost' : sz + 3 * t * sz ≤ scale * radius^(β-1))
    (hqpos : 0 < q),
    DyadicEndpointInput prime place k e E₀ L₀ w bound β γ δ c q precision receiving := by
  intro U radius t r B F L _ _ _ _ _ _ _ _ H m N s I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ scale hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack budget hC hbudget hd
  intro X Ξ _ _ polyL d₀ mass hmass hdeg hrow places n m₂ bits₀ M T rank
  intro encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost
    ε herr hb₀ hB₁ hρ _ _ Rows Cols _ _ _ _ emb ii hii rowEquiv f A D b hda hA hdA'
    principal logCost entryCost raw size shifts tol errorRank power hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx'
  intro hnum A₁ ha hc localM pt pair hq hprice fieldCost hf hprec hpos hr hminor fw a₁ b₁' bound' hm₀ hL hfield hden w₁ sz hsz hfk hw₁ hbt hX heps hcost' hqpos target build
  refine build (H:=H) (m:=m) (N:=N) (s:=s) (n:=n) (ι:=MarkParam I₁ J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag places scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd
    (streamLetters places polyL) d₀ mass hmass (streamLetters_mass places polyL hdeg hrow) encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost
    ε herr hb₀ hB₁ hρ emb ii hii rowEquiv f A D hda hA hdA'
    principal raw size hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx' ?_
  intro denom hdenom hlog shift weight corr out input tensor hshift hrk hwden hcden hoden hiden whole happrox
    totalDen ht hnorm hclear hall coeffMass d P poly term op dim' loss' R' coreBound'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆⟩ := hnum
  refine ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,rfl,?_⟩
  refine dyadicStreamActual prime place t precision q scale radius β γ δ ε polyL raw x digitsOf shift weight corr out input imag k d₀ receiving bits₀ A₁ ha hc localM pt pair hwden hcden hoden hiden ?_ (fun z => (word_length z).le) totalDen ht (fun i j => hclear (i.1,i.2,j)) hq hprice denom logCost fieldCost hlog hnorm hf hprec ?_ hpos hr hminor fw hm₀ hL hfield hden w₁ sz hsz hfk hw₁ hbt U M T rank mass hmass hdeg hrow whole hX heps hcost' hqpos
  · intro z j hj
    obtain ⟨d,heq⟩ := hrep z _ (hshift z j hj)
    simpa only [heq,List.length_map,digitLetters_length] using (le_refl (k*(3*2^k)))
  · exact pow_pos (lt_of_lt_of_le (show 0 < (1024:ℕ) by decide) hU) _

#print axioms dyadicStreamEndpoint
end Q484.SingleCrystal
