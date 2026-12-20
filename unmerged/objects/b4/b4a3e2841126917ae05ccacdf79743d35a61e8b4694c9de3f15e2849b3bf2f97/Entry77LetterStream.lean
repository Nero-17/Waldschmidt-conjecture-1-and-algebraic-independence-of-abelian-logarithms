import Q484.Katz.Entry77ConditionalStream
import Q484.Katz.Entry77LetterError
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

set_option maxHeartbeats 14000000

def Entry77FiniteWords {F V X Ξ S : Type} [Field F] {L : S → Type} [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* L v) (pt : ∀ v, V → L v) (raw : Ξ → Matrix X X F)
    (polyL : S → Ξ → Matrix X X (MvPolynomial V F)) (localM scale : ℝ) (receiving : Prop) : Prop :=
  ∃ (K W T : Type) (_ : NormedField K) (_ : IsUltrametricDist K)
    (lift : ∀ v, L v →+* K) (s : Finset T) (c : S → Ξ → X → X → T → K)
    (words : S → Ξ → X → X → T → List W)
    (pureJet recvJet : W → K) (cutJet : S → W → K) (δ : ℝ),
    (∀ v a, ‖lift v a‖ = ‖a‖) ∧ (∀ w, ‖pureJet w‖ ≤ 1) ∧
    (∀ v z i j t, t ∈ s → ‖c v z i j t‖ ≤ (2:ℝ)^localM) ∧
    (∀ v z i j, lift v (σ v (raw z i j)) = jetLetter s (c v z i j) (words v z i j) pureJet) ∧
    0 ≤ δ ∧ (2:ℝ)^localM * δ ≤ (2:ℝ)^(-40*scale) ∧
    (∀ v w, ‖recvJet w - cutJet v w‖ ≤ δ) ∧ δ ≤ 1 ∧
    (∀ v z i j, lift v (eval (pt v) (MvPolynomial.map (σ v) (polyL v z i j))) =
      jetLetter s (c v z i j) (words v z i j) (cutJet v)) ∧ (receiving → recvJet = pureJet)

theorem Entry77FiniteWords.bounds {F V X Ξ S : Type} [Field F] {L : S → Type} [∀ v, NormedField (L v)]
    {σ : ∀ v, F →+* L v} {pt : ∀ v, V → L v} {raw : Ξ → Matrix X X F}
    {polyL : S → Ξ → Matrix X X (MvPolynomial V F)} {localM scale : ℝ} {receiving : Prop}
    (h : Entry77FiniteWords σ pt raw polyL localM scale receiving) :
    (∀ v z i j, ‖σ v (raw z i j)‖ ≤ (2:ℝ)^localM) ∧
    (receiving → ∀ v z i j, localPair ((2:ℝ)^localM) ((2:ℝ)^(-40*scale))
      (σ v (raw z i j)) (eval (pt v) (MvPolynomial.map (σ v) (polyL v z i j)))) := by
  obtain ⟨K,W,T,field,ultra,lift,s,c,words,pureJet,recvJet,cutJet,δ,iso,unit,bound,hr,hd,price,hcut,small,hp,eq⟩ := h
  letI := field
  letI := ultra
  have b := entry77LetterError σ lift iso pt raw polyL s c words pureJet recvJet cutJet
    localM scale unit bound hr δ hd price hcut small hp
  exact ⟨b.1,fun h => b.2 (eq h)⟩

def Entry77LetterStream {Base : Type} [Field Base] [NumberField Base]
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
    (letters : Entry77FiniteWords (L := fun v => receiveField F prime place v) (fun v => algebraMap F (receiveField F prime place v)) pt raw polyL localM scale receiving)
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

theorem entry77LetterStream {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (q precision : ℕ) (receiving : Prop)    (src : Entry77LetterStream prime place k e E₀ L₀ w bound β γ δ c q precision receiving) :
    Entry77ConditionalStream prime place k e E₀ L₀ w bound β γ δ c q precision receiving := by
  intro target cont
  apply src target
  intro s N x F L _ _ _ _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ scale hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack budget hC hbudget hd
  intro X Ξ _ _ polyL d₀ mass hmass hdeg hrow m₂ W logCost M T bits₀ rank
  intro encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal raw hE he size
  intro opBound dim loss R coreBound bits width family height hnum ideal ha hc localM pt letters
  have b := letters.bounds
  exact cont (F:=F) (L:=L) (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J)
    imag himag scale hB hw hw' (Copies:=Copies) (ρ:=ρ) planar hs hu hsU hwidth pack budget hC hbudget hd
    polyL d₀ mass hmass hdeg hrow (m₂:=m₂) W logCost encode r₁ bound₀ B₁ b₁ gap large digitsOf
    fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn
    principal raw hE he size hnum ideal ha hc localM pt b.1 b.2

#print axioms entry77LetterStream
end Q484.Katz
