import Q484.SingleCrystal.DyadicStreamIndexed
import Q484.SingleCrystal.StreamPrincipalPack
import Q484.SingleCrystal.DyadicStreamBlock
import Q484.SingleCrystal.DyadicStreamPrincipal
import Q484.SingleCrystal.DyadicStreamEndpoint
import Q484.SingleCrystal.DyadicPrincipal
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
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
open Q484.Stopping
set_option exponentiation.threshold 1100
private theorem reindexStreamPack {I Copies J Y : Type} [Fintype I] [Fintype Copies] [Fintype J] [Fintype Y]
    {m s D₁ U : ℕ} (eq : Fintype.card J = Fintype.card Y)
    {copies r : ℕ} (hc₀ : Fintype.card Copies = copies) (hr₀ : Fintype.card I = r)
    (h :
      let ρ := ⌊(copies:ℝ)*r*(Fintype.card Y)*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card Y) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card Y*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × Y)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2)) :
      let ρ := ⌊(Fintype.card Copies:ℝ)*Fintype.card I*(Fintype.card Y)*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) := by
  subst copies r
  intro ρ
  obtain ⟨hs,hu,hsU,hd,hp,hr,hw,hl,hc⟩ := h
  rw [eq]
  refine ⟨hs,hu,hsU,hd,hp,hr,hw,hl,?_⟩
  rw [Fintype.card_prod,Fintype.card_prod,eq]
  rw [Fintype.card_prod,Fintype.card_prod] at hc
  exact hc

theorem dyadicStreamJoinedPack {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e E₀ L₀ w bound : ℕ) (β γ δ c : ℝ) (qSeq : ℕ → ℕ) {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) {d : ℕ} (hdim₀ : 0 < d) :
    ∀ᶠ a in atTop,
    let q := qSeq a
    let precision := seq a
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    let B := ⌈(Q484.Scales.X precision)^3⌉₊
    let U := auxU k precision
    let V := U*((waveIndices x).card+1)
    let J₀ := precision * ⌈smoothR precision⌉₊^(k+65)
    let P₀ := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    let full := collapsedFull P₀ (Fin k → Fin B)
    let total := d^k*full.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty (Fin B)],
    let W₀ := (Fin k × Fin B → JetIndex d J₀)
    let Y := JetIndex (fullᶜ).card (jetOrder precision) × (((P₀ → ZMod N) × W₀) × (Fin slots → Fin N))
    ∀ {m H : ℕ} {J : Type} [Fintype J] [DecidableEq J], m = total → H = Fintype.card Y → Fintype.card J = H →
    let D₁ := Fintype.card (sliceData H m N s)
    let T₁ := log D₁ + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T₁⌉₊
    let I := Fin r
    let Copies := Fin (uniformActive (N^m) r V)
    0 < H → N^m * H ≤ 2^(U/2) →
    ∀
    (receiving : Prop)
     {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]

    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    (scale : ℝ) (hB : 1 ≤ ((2:ℝ)^(precision^bound)))
    (hw : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hw' : (2 : ℝ)^(scale * (smoothR precision)^(β + γ + 2)) ≤ 2^(2^(auxU k precision):ℕ))
    {Γ : Type}
    (planar : PlanarInput Γ)
    (budget : ℝ) (hC : 1 ≤ budget) (hbudget : budget + 2 / (2 : ℝ)^(2^(auxU k precision):ℕ) ≤ ((2:ℝ)^(precision^bound)))
    (hd : budget ≤ 2^(2^(auxU k precision):ℕ))


    {X Ξ : Type} [Fintype X] [DecidableEq X]
    {Z : Type}
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (mass₀ local₀ prec₀ : ℝ)
    (D₀ : Ideal (𝓞 F)) (hD : D₀ ≠ ⊥)
    (hd₀ : ∀ w z i j, (P w z i j).totalDegree ≤ degree)
    (hc₀ : ∀ w z i j, gridIdealClear D₀ (P w z i j))
    (ha₀ : ∀ w (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (P w z i j) ≤ mass₀)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (hp₀ : ∀ v z i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
      (algebraMap F (receiveField F prime place v) (raw₀ z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (P v z i j))))
    (hm₀ : 0 ≤ local₀) (slack : local₀*k ≤ 40*(prec₀-scale))
    (expand : Ξ → List Z) (hl : ∀ a, (expand a).length ≤ k)
    (raw : Ξ → Matrix X X F) (hR : ∀ a, raw a = ((expand a).map raw₀).prod),
    let polyL := fun w a => ((expand a).map (P w)).prod
    let d₀ := k*degree
    let mass := (max 1 mass₀)^k
    let ideal := D₀^k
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
    (ε : ℝ)
    (herr : 0 ≤ ε) (hb₀ : 0 ≤ bound₀) (hB₁ : 0 ≤ B₁)

    {Rows Cols : Type}
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    (emb : F →ₐ[ℚ] ℂ)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin N) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
    (hda : D * A = 1)
    (hA : ∀ i j, ‖A i j‖ ≤ (2:ℝ)^W) (hdA : ∀ i j, ‖D i j‖ ≤ (2:ℝ)^W)
    (hW : 0 ≤ W)
    (hdim : Fintype.card X ≤ 2^((auxU k precision)/2))
    (principal : Fin (m*s) × Bool → ℤ → Matrix X X ℂ)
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

    let height := (precision:ℝ)*(smoothR precision)^c
    ∀ (hnum :
    ((dim : ℝ) * bound₀ + 1)^2 * R + coreBound ≤ budget ∧
    (dim : ℝ) * R * ((dim : ℝ)^(m*s) * ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * loss ≤ ε ∧



    Nonempty (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ∧
    (          (Fintype.card X : ℝ)^(m*s+1) * (2^M + 2 / (2 : ℝ)^bits₀)^2 *
          (((waveIndices x).card : ℝ) * ((1 + 2 / (2 : ℝ)^bits₀) * ((2:ℝ)^logCost)) +
            (rank : ℝ) * (1 + 2 / (2 : ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2 : ℝ)^bits₀))^(m*s) ≤ 1 + sqrt (Fintype.card ((Fin 3 → Fin bits → Fin 2) × (Fin 2 → Fin width))) *
          (2:ℝ)^height) ∧
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ precision ^ e ∧

    Fintype.card (↥(primesOverFinset place (𝓞 F)) × (MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) × (F →ₐ[L] ℂ)) ≤ 2^((auxU k precision)^2) ∧
    (precision:ℝ) ≤ scale ∧ (primesOverFinset place (𝓞 F)).card ≤ precision^E₀ ∧ (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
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

  filter_upwards [dyadicStreamIndexed prime place k e E₀ L₀ w bound β γ δ c qSeq paper hk,
    streamPrincipalPack paper hk hdim₀] with a h box
  intro q precision s N x B U V J₀ P₀ full total slots nz nb W₀ Y m H J _ _ heqm heqH heqJ D₁ T₁ r I Copies hH hx
  have packed :
      let ρ := ⌊(Fintype.card Copies:ℝ)*Fintype.card I*H*((U:ℝ)^500)⁻¹⌋₊
      0 < m*s ∧ 40 ≤ (U:ℝ) ∧ ((m*s:ℕ):ℝ) ≤ U ∧ 0 < D₁ ∧
      Packing (m*s) D₁ U (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ ∧
      ⌊(Fintype.card Copies:ℝ)*Fintype.card I*Fintype.card J*((U:ℝ)^500)⁻¹⌋₊ ≤ ρ ∧
      D₁ ≤ 2^U ∧ log D₁ / log 2 ≤ (U:ℝ) ∧
      Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*U^2) := by
    subst heqm heqH
    exact reindexStreamPack (I:=I) (Copies:=Copies) (m:=total) (s:=s) (D₁:=D₁) (U:=U) heqJ
      (Fintype.card_fin _) (Fintype.card_fin _) (box hH hx)
  obtain ⟨hs,hu,hsU,hwidth,pack,hρ,hwidthU,hlog,hrows⟩ := packed
  have hmp : 0 < m := Nat.pos_of_mul_pos_right hs
  intro receiving F L _ _ _ _ _ _ _ _ I₁ J₁ _ _ _ _ _ _ imag himag _ scale hB hw hw' Γ planar budget hC hbudget hd
  intro X Ξ _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt hp₀ hm₀ slack expand hl raw hR polyL d₀ mass ideal localM
  intro m₂ W logCost M T bits₀ rank encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hdim principal hE he size opBound dim loss R coreBound bits width height hnum
  obtain ⟨h1,h2,h3,h4,h5,h7⟩ := hnum
  have hb := (planar.stations hs hu hsU).bounds
  exact h receiving (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd
    P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt hp₀ hm₀ slack expand hl raw hR
    (m₂:=m₂) W logCost encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim pack.hs principal hE he size
    ⟨h1,h2,h3,h4,Nat.le_of_succ_le pack.hs,hwidthU,hlog,h5,hb.1.le,hb.2.trans (by norm_num),hrows,h7⟩

#print axioms dyadicStreamJoinedPack
end Q484.SingleCrystal









