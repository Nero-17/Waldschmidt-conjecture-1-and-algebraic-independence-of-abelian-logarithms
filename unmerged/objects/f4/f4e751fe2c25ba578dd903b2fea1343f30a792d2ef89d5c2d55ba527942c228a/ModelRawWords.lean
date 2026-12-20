import Q484.SingleCrystal.ModelTarget
import Q484.SingleCrystal.ModelLetters
import Q484.SingleCrystal.ModelWordHeight
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192
theorem StationNetwork.ofRawWords {sizes degrees : ℕ → ℕ} (h : PaperScale sizes degrees)
    {k : ℕ} (hk : 0 < k) {α β γ δ : ℝ}
    (ha : 0 < α) (hβ : 0 < β) (hc : 0 ≤ γ) (hδ : β+γ+3 < δ)
    (c : ℝ) (e E₀ L₀ w bound : ℕ) :
    ∀ᶠ i in atTop,
    let precision := sizes i
    let U := auxU k precision
    let u := (U : ℝ)
    let radius := smoothR precision
    let t := U^100
    let q := upperQ α precision (degrees i)
    let r : ℕ := 2^U
    let B := (2:ℝ)^(precision^bound)
    ∀ {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {Space : Type} [NormedAddCommGroup Space] [NormedSpace ℂ Space]
    {H m N s n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (places : Finset (Ideal (RingOfIntegers F)))
    (scale : ℝ) (hB : 1 ≤ B)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^r ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^r)
    {Λ : Type} (W : Submodule ℂ Space) (Φ : Space →L[ℂ] ℂ) (Z : Λ → Space)
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ (U:ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ U)
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^r ≤ B)
    (hd : budget ≤ 2^r)


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial ι F))
    (d₀ : ℕ) (mass : ℝ) (hmass : 0 ≤ mass)
    (hh : ∀ v ∈ places, ∀ l i j, (letters v l i j).totalDegree ≤ d₀ ∧
      ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ (letters v l i j).support, ‖τ ((letters v l i j).coeff e)‖ ≤ mass)
    {m₂ bits₀ M T rank : ℕ}
    (G : Ideal (𝓞 F))
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (r₁ : ℕ) (x bound₀ B₁ b₁ gap large : ℝ)
    (digitsOf : Fin (m*s) × Bool → ℤ → List Ξ)
    (fiber : ∀ v ∈ places, ∀ (node : ι → Fin n) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := m₂) (fun l => (letters v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom encode J Copies I U r₁ x bound₀ B₁ b₁ gap)
    (hlarge : 1 ≤ large) (hgap : 0 ≤ gap) (hb₁ : b₁ + gap ≤ large) 
    (hmem : ∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter m₂ l ∧ encode t l = q)
    (hrep : ∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters m₂ d).map (encode t))
    (hcost : rank ≤ r₁)
    (ε scaleBound : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁) (hs₀ : 0 ≤ scaleBound)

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
    ∃ denom : Ideal (𝓞 F), denom ≠ ⊥ ∧ normalizedLogNorm denom ≤ logCost * Real.log 2 ∧
    ∃ shift : Fin (m*s) × Bool → ℕ → ℤ,
    ∃ weight : Fin (m*s) × Bool → ℕ → F,
    ∃ corr : Fin (m*s) × Bool → Matrix X X F,
    ∃ out : Matrix (sliceEndpoint H m N s) X F, ∃ input : Matrix X (sliceEndpoint H m N s) F,
      let tensor := sliceK ((fun t => ∑ k ∈ waveIndices x, weight t k • shifts t (shift t k)) + corr)
        word out input
      (∀ t k, k ∈ waveIndices x → |shift t k| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) ∧
      (∀ t (τ : F →+* ℂ), ((corr t).map τ).rank ≤ rank) ∧
      (∀ t k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits₀) : 𝓞 F)}) (weight t k)) ∧
      (∀ t j k, IdealClears ((Ideal.span {(↑((2 : ℕ)^bits₀) : 𝓞 F)})^2) (corr t j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits₀) : 𝓞 F)}) (out j k)) ∧
      (∀ j k, IdealClears (Ideal.span {(↑((2 : ℕ)^bits₀) : 𝓞 F)}) (input j k)) ∧
      WholeHeight bits₀ U M T rank weight corr out input ∧
      Real.sqrt (∑ a, ‖emb (tensor a) - exactTest N s m H a‖^2) ≤
        1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) ∧
      ∃ totalDen : Ideal (𝓞 F), totalDen ≠ ⊥ ∧
        normalizedLogNorm totalDen = 2 * (bits₀ * Real.log 2) +
          ((m*s : ℕ) : ℝ) * (2 * (bits₀ * Real.log 2) + normalizedLogNorm denom) ∧
        (∀ a, IdealClears totalDen (tensor a)) ∧
        (∀ (τ : F →+* ℂ) a, ‖τ (tensor a)‖ ≤
          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s)) ∧
    (
    let coeffMass := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k))
    let d := k*(3*2^k)*d₀
    let P := fun v t z => ((digitsOf t z).map (letters v)).prod
    let poly := fun v t => (∑ j ∈ waveIndices x, (C (weight t j) : MvPolynomial ι F) • P v t (shift t j)) + (corr t).map C
    let term := fun v => sliceMatrix (poly v) word (out.map C) (input.map C)
    let opBound := coeffMass * (max 1 (n : ℝ)) ^ d
    let dim := Fintype.card X
    let loss := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      (((k * (3 * 2^k) : ℕ) : ℝ) * (dim * large)^(k * (3 * 2^k)) * gap))
    let R := (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * opBound) +
      (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀) + loss) +
      scaleBound * (2^M + 2 / (2 : ℝ)^bits₀) + (2^M + 2 / (2 : ℝ)^bits₀)
    let coreBound := ((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) *
      ((Fintype.card J:ℝ) * B₁)^(k * (3 * 2^k)))
    ((dim : ℝ) * bound₀ + 1)^2 * R + coreBound ≤ budget →
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * loss ≤ ε →
    ∀ a ∈ G, a ≠ 0 → (∀ τ : F →ₐ[ℚ] ℂ, ‖τ (algebraMap (𝓞 F) F a)‖ ≤ scaleBound) →
    let sample := fun v (node : ι → Fin n) => algebraMap (𝓞 F) F a • (term v).map (eval (fun i => ((node i).val : F)))

    Nonempty (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) →
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*radius^c
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * entryCost) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*U+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) →
    bits ≤ U → width ≤ 2^U → log width / log 2 ≤ U →
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e → 
     0 ≤ family.scale → family.scale ≤ 3 →
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) →
    Fintype.card (↥places × (ι → Fin n) × (F →ₐ[L] ℂ)) ≤ 2^(U^2) →
    (precision:ℝ) ≤ scale → places.card ≤ precision^E₀ → n ≤ precision^L₀ → Fintype.card ι ≤ w →
    ∃ Y : Ideal (RingOfIntegers F) → (ι → Fin n) → (F →ₐ[ℚ] ℂ) →
      ((sliceWords m s × sliceEndpoint H m N s) × sliceEndpoint H m N s → ℂ),
    (∀ v ∈ places, ∀ i τ, pairedProlongation L τ →
      ‖(fun ab : (sliceWords m s × sliceEndpoint H m N s) × sliceEndpoint H m N s => τ (sample v i ab.1 ab.2)) - Y v i τ‖ ≤ ε) ∧
    ∀ (ξ : F)
    (err : Ideal (RingOfIntegers F) → (ι → Fin n) → ℝ)
    (lift : Ideal (RingOfIntegers F) → (ι → Fin n) → F)
    (hlift : ∀ v ∈ places, ∀ i,
      ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        ‖τ (lift v i)‖ ≤ (2 : ℝ)^(scale * radius^(β + γ + 2))),

    (∀ v ∈ places, ∀ j, err v j ≤ discTraceError scale radius β γ δ) →

    let matrix := fun i j => tensor (sliceCoords H m N s (i,j))
    (∀ τ : F →ₐ[ℚ] ℂ, ‖τ ξ - originalCenter emb τ‖ ≤ (2 : ℝ) ^ (-(q : ℤ))) →
    StationNetwork W Φ Z bits width t precision q places ξ (fun x => pathTensor matrix x.1 x.2)
      (fun v i => ∑ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
        τ (lift v i) • sampleTensorFrob (stationRead (H := H) (m := m) (N := N) (s := s) entryRead) t (Y v i τ)) err) := by
  filter_upwards [StationNetwork.ofLetters h hk ha hβ hc hδ c e E₀ L₀ w bound] with i hb
  intro precision U radius t q r B F L _ _ _ _ _ _ _ Space _ _ H m N s n ι _ _ I J _ _ _ _
  intro imag himag _ places scale hB hw hw' Λ W Φ Z Copies _ _ ρ Γ planar hs hu hsU hwidth pack budget hC hbudget hd
  intro X Ξ _ _ letters d₀ mass hmass hh m₂ bits₀ M T rank
  intro G encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost
    ε scaleBound herr hb₀ hB₁ hs₀ hρ _ _ Rows Cols _ _ _ _ emb ii hii rowEquiv f A D b hda hA hdA'
    principal logCost entryCost raw size shifts tol errorRank power hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx'
  obtain ⟨denom,hden,hlog,shift,weight,corr,out,input,hshift,hrk,hwden,hcden,hoden,hiden,height₀,happrox,
    totalDen,ht,hnorm,hclear,hall⟩ :=
    wholeHeightOfWords emb.toRingHom ii hii bits₀ rowEquiv f A D hda hA hdA' x principal raw digitsOf size
      hE he hM hsmall hsize hrank hrd hbits hdim hn hU hm hp hx hx'
  refine ⟨denom,hden,hlog,shift,weight,corr,out,input,hshift,hrk,hwden,hcden,hoden,hiden,height₀,happrox,
    totalDen,ht,hnorm,hclear,?_,?_⟩
  · exact hall

  intro coeffMass d P poly term opBound dim loss R coreBound hcost₀ htol a ha₀ hne hscale sample hterms
    bits width family height hentry hbits₁ hwidth₁ hlog₁ hf hdiam hd3 hij ht₁ hscale₁ hv hn₁ hi
  let tensor := sliceK ((fun t => ∑ k ∈ waveIndices x, weight t k • shifts t (shift t k)) + corr)
        word out input
  obtain ⟨Z₀,hz,hid⟩ := stationWordTarget (U := U) tensor emb happrox
  obtain ⟨Y,near,net⟩ := hb (I := I) (J := J) (Copies := Copies) imag himag places scale hB hw hw' W Φ Z
    planar hs hu hsU hwidth pack budget hC hbudget hd letters d₀ mass hmass hh G encode r₁ x
    bound₀ B₁ b₁ gap large out input weight corr digitsOf shift fiber hlarge hgap hb₁ hshift hmem hrep
    height₀ hrk hcost ε scaleBound herr hb₀ hB₁ hs₀ hρ hcost₀ htol a ha₀ hne hscale hterms
    height Z₀ hbits₁ hwidth₁ hlog₁ hf le_rfl hz hdiam hd3 hij ht₁ hscale₁ hv hn₁ hi
  refine ⟨Y,near,?_⟩
  intro ξ err lift hlift he₀ matrix center
  have hne' : conjEmbedding emb ≠ emb := by
    intro heq
    have hh₀ := DFunLike.congr_fun heq ii
    change star (emb ii) = emb ii at hh₀
    rw [hii] at hh₀
    have heq₀ := congrArg Complex.im hh₀
    change -(Complex.I.im) = Complex.I.im at heq₀
    norm_num at heq₀
  exact net ξ err lift hlift he₀ _ matrix rfl emb hne' center
    (fun τ i j => (hall τ.toRingHom (sliceCoords H m N s (i,j))).trans hentry) hid

#print axioms StationNetwork.ofRawWords
end Q484.SingleCrystal
