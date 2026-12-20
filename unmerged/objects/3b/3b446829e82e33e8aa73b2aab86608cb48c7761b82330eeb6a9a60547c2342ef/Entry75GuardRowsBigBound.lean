import Q484.SignedDirection.Entry75GuardUnifiedJetBigBound
import Q484.SingleCrystal.WindowDyadicRows
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option linter.unusedVariables false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
open Q484.Stopping

def entry75GuardEstimatesBigBound {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k L₀ w bound : ℕ) (β γ δ c α r : ℝ) (precision degreeIndex : ℕ)
    (F : Type) [Field F] [NumberField F] [Algebra Base F] (receiving : Prop) : Prop :=
    let scale := Q484.Scales.precision α precision degreeIndex / 2
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀ result : Prop, (∀
    {L : Type} [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    {X Ξ : Type} [Fintype X] [DecidableEq X]
    {Z : Type}
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (mass₀ local₀ prec₀ : ℝ)
    (D₀ : Ideal (𝓞 F))
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (denCost : ℝ)
    (jet : D₀ ≠ ⊥ ∧ normalizedLogNorm D₀ ≤ denCost ∧
      (∀ w l i j, (P w l i j).totalDegree ≤ degree) ∧
      (∀ w l i j, gridIdealClear D₀ (P w l i j)) ∧
      (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (P w l i j) ≤ mass₀) ∧
      (∀ v l i j, ‖algebraMap F (receiveField F prime place v) (raw₀ l i j)‖ ≤ (2:ℝ)^local₀) ∧
      (receiving → ∀ v l i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
        (algebraMap F (receiveField F prime place v) (raw₀ l i j))
        (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (P v l i j)))))
    (hm₀ : 0 ≤ local₀) (slack : local₀*k ≤ 40*(prec₀-scale))
    (expand : Ξ → List Z) (hl : ∀ a, (expand a).length ≤ k)
    (raw : Ξ → Matrix X X F) (hR : ∀ a, raw a = ((expand a).map raw₀).prod),
    let polyL := fun w a => ((expand a).map (P w)).prod
    let d₀ := k*degree
    let mass := (max 1 mass₀)^k

    let localM := local₀*(k+1)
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
    (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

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
    (hE : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤ (Fintype.card X:ℝ) / smoothR precision^10)
    (he : ∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (((digitsOf t shift).map raw).prod i j)‖ ≤ 1 / (2:ℝ)^(gridP (auxU k precision) ⌊W⌋₊ + auxU k precision + 2))
    (arch cost : ℝ)
    (hraw : ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ normalizedLogNorm I ≤ cost ∧
        (∀ z i j, IdealClears I (raw₀ z i j)) ∧
        ∀ z (σ : F →+* ℂ) i j, ‖σ (raw₀ z i j)‖ ≤ (2:ℝ)^arch)
    (harch : 0 ≤ arch)
    (hlog : ((k*(3*2^k):ℕ):ℝ)*((k:ℝ)*cost) ≤ logCost*Real.log 2)
    (hbound : ((k*(3*2^k):ℕ):ℝ)*((auxU k precision:ℝ)+(k:ℝ)*((auxU k precision:ℝ)+arch+1)+1) ≤ logCost),
    let opBound := (1 + (Fintype.card X:ℝ)*mass)^(k*(3*2^k)) * (max 1 ((((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1:ℕ):ℝ))^(k*(3*2^k)*d₀)
    let dim := Fintype.card X
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let height := (precision:ℝ)*(smoothR precision)^c
    ∀ (t : ℕ) (ht : 3 ≤ t) (htop : (t:ℝ) ≤ Q484.Scales.precision α precision degreeIndex * (smoothR precision)^r)
    (hexpt : 2*auxU k precision+2*M+T+1 ≤ t)
    (hwave : ((waveIndices x).card:ℝ) ≤ 2^t) (hrank : (rank:ℝ) ≤ 2^t)
    (hxd : (dim:ℝ) ≤ 2^t) (hjd : (Fintype.card J:ℝ) ≤ 2^t)
    (hop : opBound ≤ 2^t) (hbd : bound₀ ≤ (2:ℝ)^(precision^10)) (hbj : B₁ ≤ 2^t)
    (hlg : large ≤ 2^t)
    (hgap' : gap ≤ (2:ℝ)^(-(scale*(smoothR precision)^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+((k*(3*2^k):ℕ):ℝ)+((t:ℝ)+t)*((k*(3*2^k):ℕ):ℝ))))
    (hnum :
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (hW₀ : W ≤ (precision:ℝ)*smoothR precision^r)
    (hlocal : localM ≤ (precision:ℝ)*smoothR precision^r)
    (hlog₀ : logCost ≤ (precision:ℝ)*smoothR precision^r)
    (hminor : (smoothR precision) ^ (-γ) * (Module.finrank ℚ L : ℝ) < 2)
    (hbit : (bits₀:ℝ) ≤ (precision:ℝ)*smoothR precision^r)
    (hDcost : denCost ≤ (Q484.Scales.precision α precision degreeIndex*smoothR precision^r) * Real.log 2)
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : width ≤ 2^w₁) (hbt : 3 * (bits : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz)
    (hcost' : sz + 3 * ((auxU k precision)^100:ℕ) * sz ≤ scale * (smoothR precision)^(β-1)),
      result) → result

theorem entry75GuardRowsBigBound {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k L₀ w bound : ℕ) (β γ δ c α r : ℝ) (hα : 0 < α) (hr₀ : 0 ≤ r)
    (b : ℕ) {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) (hb : 11 ≤ bound) (hβ : r+1 < β)
    (M : ℕ → Type) [∀ i, Field (M i)] [∀ i, NumberField (M i)] [∀ i, Algebra Base (M i)]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (cost : ∃ C : ℝ, ∀ᶠ t in atTop, (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
      C * ((seq t ^ k : ℕ) : ℝ)^b) :
    ∀ᶠ a in atTop, ∀ {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
      (p : MvPolynomial (MarkIndex I (PairIndex I) ⊕ (Fin 2 × Fin 2)) ℚ)
      (mp : MarkIndex I (PairIndex I) → K) (B : Matrix (Fin 2) (Fin 2) K)
      (U : Matrix (Fin 2) (Fin 2) ℂ) (F : Set (FrameWord I (PairIndex I) (2 * degreeBound p) → ℤ))
      {n : ℕ} (y : Node I (PairIndex I) n) (cross : Node I (PairIndex I) n → Cross I (PairIndex I) ℂ)
      (c₀ z : Cross I (PairIndex I) K),
    let sub := equationSpace ℂ F
    let form := frameForm (Q484.JointCrystal.coeff p)
    let jet := physicalJet (2 * degreeBound p) U cross (gridValue p) y
    (sub ⊓ LinearMap.ker form.toLinearMap < sub →
      ∀ v : Node I (PairIndex I) n → FrameTensor I (PairIndex I) (2 * degreeBound p),
      (∀ i, v i ∈ sub) → (∀ i, form (v i) = 0) →
      (∀ i, ‖jet i - v i‖ ≤ ((2:ℝ)^((seq a)^4))⁻¹) →
      entry75GuardEstimatesBigBound prime place k L₀ w bound β γ δ c α r (seq a) (deg a) (M a)
        (receivingJet p mp B c₀ z y = Q484.Readout.pureCoordinates (2 * degreeBound p)
          (jetDirection I (PairIndex I) K))) →
    WindowDyadicRows prime place k (k*b+1) (k*b+1) L₀ w bound β γ δ c
      (upperQ α (seq a) (deg a)) p mp B U F (seq a) y cross c₀ z := by
  obtain ⟨C,hC⟩ := cost
  filter_upwards [dyadicGuardUnifiedJetBigBound prime place k (k*b+1) L₀ w bound β γ δ c α r hα hr₀ b C paper hk hb hβ,hC] with a h hfield
  intro I' K _ _ _ _ _ _ _ p mp B U F n y cross c₀ z sub form jet data lt v hv heq near
  refine data lt v hv heq near _ ?_
  intro L _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack
  intro X Ξ _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack expand hl raw hR polyL d₀ mass localM
  intro m₂ W logCost Mgrid T bits₀ rank encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
  intro opBound dim bits width family height t ht htop hexpt hwave hrank hxd hjd hop hbd hbj hlg hgap' hnum
  intro hW₀ hlocal hlog₀ hminor hbit hDcost w₁ sz hsz hfk hw₁ hbt hX hcost'
  exact h _ (F:=M a) (L:=L) (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag hB hw hw' planar hs hu hsU hwidth pack
    P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack expand hl raw hR
    (m₂:=m₂) W logCost encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
    t ht htop hexpt hwave hrank hxd hjd hop hbd hbj hlg hgap' hnum
    hW₀ hlocal hlog₀ hminor (ball (M a)) hfield le_rfl hbit hDcost w₁ sz hsz hfk hw₁ hbt hX hcost'
#print axioms entry75GuardRowsBigBound
end Q484.SingleCrystal


