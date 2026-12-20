import Q484.SingleCrystal.StreamWideDen
import Q484.SingleCrystal.StreamPrincipalSplitLimit
import Q484.SingleCrystal.StreamPrincipalSplit
import Q484.SingleCrystal.StreamWideLimit
import Q484.SingleCrystal.DyadicStreamUnifiedField
import Q484.Katz.Entry77ConditionalStream
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
theorem dyadicStreamConditionalUnifiedJet {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e L₀ w bound : ℕ) (β γ δ c : ℝ) (α r : ℝ) (hα : 0 < α) (hr₀ : 0 ≤ r) (hβ : r+1 < β) (b : ℕ) (fieldBound : ℝ) {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) (hb : 11 ≤ bound) :
    ∀ᶠ a in atTop,
    let precision := seq a
    let scale := Q484.Scales.precision α precision (deg a) / 2
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
    (receiving : Prop)
     {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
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
    ∀ (t : ℕ) (ht : 3 ≤ t) (htop : (t:ℝ) ≤ Q484.Scales.precision α precision (deg a) * (smoothR precision)^r)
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
    (fw : Q484.Local.complexBallApproximation F)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ k : ℕ) : ℝ) ^ b)
    (hexp : k*b+1 ≤ e)
    (hbit : (bits₀:ℝ) ≤ (precision:ℝ)*smoothR precision^r)
    (hDcost : denCost ≤ (Q484.Scales.precision α precision (deg a)*smoothR precision^r) * Real.log 2)
    (w₁ : ℕ) (sz : ℝ) (hsz : 1 ≤ sz) (hfk : (Module.finrank ℚ F : ℝ) ≤ 2^sz)
    (hw₁ : width ≤ 2^w₁) (hbt : 3 * (bits : ℝ) + 2 * w₁ ≤ sz)
    (hX : (Fintype.card X:ℝ)^(bits+1) * (2^M + 2 / (2:ℝ)^bits₀)^2 *
        (((waveIndices x).card:ℝ) * ((1 + 2 / (2:ℝ)^bits₀) * opBound) +
         (rank:ℝ) * (1 + 2 / (2:ℝ)^bits₀) * (2^(2*(auxU k precision)+2*M+T+1) + 2 / (2:ℝ)^bits₀))^bits + 1 ≤ 2^sz)
    (hcost' : sz + 3 * ((auxU k precision)^100:ℕ) * sz ≤ scale * (smoothR precision)^(β-1)),
    DyadicEndpointInput prime place k e e L₀ w bound β γ δ c (upperQ α precision (deg a)) precision receiving := by

  filter_upwards [dyadicPrincipal paper hk,
    paper.m_top.eventually (streamPrincipalCard (k:=k) (by omega) e L₀ w),
    streamWideDen paper k b (k*(3*2^k)) k hα hr₀ β hβ,
    paper.m_top.eventually (streamUnifiedField k b fieldBound hr₀),
    streamPrincipalSplitLimit paper (show 0 < k from lt_of_lt_of_le (by decide : 0 < 2) hk) hb (k*(3*2^k)) α r,
    streamPrincipalCost paper hk hα hr₀ prime Base,
    paper.m_top.eventually (eventually_ge_atTop 1), paper.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 2)] with a h card den priced hlim hprice₀ hm hD₁ hr
  intro precision scale s N x receiving F L _ _ _ _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ hB hw hw' Copies _ _ ρ Γ planar hs hu hsU hwidth pack
  intro X Ξ _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack expand hl raw hR polyL d₀ mass localM
  intro m₂ W logCost M T bits₀ rank encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
  intro opBound dim bits width family height t ht htop hexpt hwave hrank hxd hjd hop hbd hbj hlg hgap' hnum
  intro hW₀ hlocal hlog₀ hminor fw hfield hexp hbit hDcost
  obtain ⟨hD,hdcost,hd₀,hc₀,ha₀,hnorm₀,hp₀⟩ := jet
  intro w₁ sz hsz hfk hw₁ hbt hX hcost'
  obtain ⟨hpos₀,hL,_,hfc,hf⟩ := priced F hfield
  let fieldCost := ((2 * (k*b+1) : ℕ):ℝ) * Real.logb 2 (precision:ℝ)
  have hmass : 0 ≤ mass := by unfold mass; positivity
  obtain ⟨hq,hprice,hprec⟩ := hprice₀ bits W localM logCost fieldCost
    (Nat.le_of_succ_le hn) hW₀ hlocal hlog₀ hfc
  let q := upperQ α precision (deg a)
  have hqpos : 0 < q := by
    have hdpos : 0 < deg a := hD₁
    unfold q upperQ
    exact Nat.ceil_pos.mpr (by positivity)
  have hpos : 0 < scale := lt_of_lt_of_le (Nat.cast_pos.mpr hqpos) hq
  obtain ⟨hwiden,hlimit,hu'⟩ := hlim t htop
  have ho : 0 ≤ opBound := by unfold opBound; positivity
  obtain ⟨herr,herr',hbud,hC,hbudget,hd⟩ := streamPrincipalSplit
    (U:=auxU k precision) (bits:=bits₀) (M:=M) (T:=T) (n:=bits) (p:=k*(3*2^k))
    (δ:=δ) (scale:=scale) (r:=smoothR precision)
    hpos.le (smoothR_pos precision).le (zero_le_one.trans hlarge) hgap hlg hgap' ht hwiden hlimit hu' hexpt hwave hrank hxd hjd ho hop hb₀ hbd hB₁ hbj
  let budget := (2:ℝ)^(precision^10*(2*(k*(3*2^k))+15))
  let ε := (2:ℝ)^(-(scale*(smoothR precision)^δ))
  have hden := den D₀ bits₀ (m*s) (Nat.le_of_succ_le hn) hbit (hdcost.trans hDcost)
  have hdeg : Module.finrank ℚ F ≤ precision^e := by
    have ht : (Module.finrank ℚ F : ℝ) ≤ (precision:ℝ) * ((precision ^ k : ℕ):ℝ)^b :=
      (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg F)).trans
        (hfield.trans (mul_le_mul_of_nonneg_right hL (by positivity)))
    have ht' : Module.finrank ℚ F ≤ precision * (precision^k)^b := by exact_mod_cast ht
    apply ht'.trans
    rw [← pow_mul, mul_comm precision, ← pow_succ]
    exact Nat.pow_le_pow_right hpos₀ hexp
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := And.intro hbud (And.intro herr' hnum)
  obtain ⟨neF,hQ,_,hpr,hcard⟩ := card (F:=F) (L:=L) (P:=MarkParam I₁ J₁)
    place (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) hdeg (Nat.succ_pos _) h₁₁ h₁₂
  obtain ⟨size⟩ := streamExpandedWord (m:=m) (s:=s) (m₂:=m₂) (u:=auxU k precision)
    raw₀ expand hl raw hR encode digitsOf hrep hdim hraw harch hlog hbound
  have hdegL := fun v z i j => (streamWordBound _ (hl z) (hd₀ v) (hc₀ v) i j).1
  have hcL := fun v z i j => (streamWordBound _ (hl z) (hd₀ v) (hc₀ v) i j).2
  have hrowL := fun v τ z i => streamWordMass _ (ha₀ v) _ (hl z) τ i
  obtain ⟨ii,hii,ne,hsize,hE',he',hM,hsmall,hsize',hrank,hrd,hbits,hdim',hn',hU,hm,hp,hx,hx',_,_⟩ :=
    h emb imag himag rowEquiv f A D (W:=W) (budget:=logCost) hda hA hdA hW hH hmp hdim hn principal raw digitsOf hE he size
  letI : Nonempty (sliceData H m N s) := ne
  refine conditionalStreamEndpoint prime place k e e L₀ w bound β γ δ c q precision receiving
    (H:=H) (m:=m) (N:=N) (s:=s) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag scale hB hw hw' planar hs hu hsU hwidth pack budget hC hbudget hd polyL d₀ mass hmass hdegL hrowL
    (m₂:=m₂) (bits₀:=bits₀) (M:=M) (T:=T) (rank:=rank) encode r₁ x bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost ε herr hb₀ hB₁ hρ emb ii hii rowEquiv f A D hda hA hdA principal (logCost:=logCost) (entryCost:=((2:ℝ)^logCost)) raw hsize hE' he' hM hsmall hsize' hrank hrd hbits hdim' hn' hU hm hp hx hx'
    ⟨h₁,h₂,neF,h₃,h₄,h₅,h₆,hQ,h₇,h₈,h₉,hcard,h₁₀,hpr,h₁₁,h₁₂⟩
    (D₀^k) (pow_ne_zero k hD) hcL localM pt ?_ (fun hrx => ?_)
    hq hprice fieldCost hf hprec hpos hr hminor fw hpos₀ hL hfield hden
    w₁ sz hsz hfk hw₁ hbt hX le_rfl hcost' hqpos
  · intro v z i j
    rw [hR]
    let R₀ := fun l => (raw₀ l).map (C : F →+* MvPolynomial (MarkParam I₁ J₁) F)
    refine (streamWordPair (P:=R₀) (raw:=raw₀) (algebraMap F (receiveField F prime place v)) (pt v) (expand z) (hl z) hm₀ slack ?_ i j).1
    intro l i j
    simp only [R₀,Matrix.map_apply,map_C,eval_C]
    exact ⟨hnorm₀ v l i j,hnorm₀ v l i j,by rw [sub_self,norm_zero]; positivity⟩
  intro v z i j
  rw [hR]
  exact streamWordPair _ _ _ (hl z) hm₀ slack (hp₀ hrx v) i j
#print axioms dyadicStreamConditionalUnifiedJet
end Q484.SingleCrystal
