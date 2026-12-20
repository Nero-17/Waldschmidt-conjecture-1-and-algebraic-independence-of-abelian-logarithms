import Q484.Katz.Entry77UnifiedData
import Q484.Scales.BoxWord
import Q484.SingleCrystal.DyadicPrecision
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.Katz
open Q484.SingleCrystal
open Q484.Quant Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout MvPolynomial Real
open scoped Classical


open Filter Q484.TraceFull Q484.Scales
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open Q484.Crystal Q484.Height Q484.Division IsDedekindDomain
open Q484.CompareFull
theorem entry77MinorScale {m D : ℕ → ℕ} (h : PaperScale m D)
    {k cap : ℕ} (hk : 0 < k) (hc : 2 ≤ cap) {α : ℝ} (hα : 0 < α) (β γ : ℝ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let r : ℕ := 2^auxU k (m i)
    let B := (2:ℝ)^((m i)^cap)
    let scale := precision α (m i) (D i) / 2
    (2:ℝ)^(scale*R^(β+γ+2)) + 2 / (2:ℝ)^r ≤ B ∧
    (2:ℝ)^(scale*R^(β+γ+2)) ≤ 2^r ∧ (m i:ℝ) ≤ scale := by
  filter_upwards [h.precision_square α (β+γ+2), h.m_top.eventually (grid_size hk cap),
    h.m_top.eventually (eventually_ge_atTop 2), h.absorb k 2 0 0 (show 0 < 2*α by positivity)]
    with i hs hg hm ha
  intro R r B scale
  have hm' : (2:ℝ) ≤ m i := by exact_mod_cast hm
  have hcap : (m i:ℝ)^2 ≤ ↑(m i^cap) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by linarith) hc
  have hle (y : ℝ) (hy : y ≤ (1/2:ℝ)*↑(m i^cap)) :
      (2:ℝ)^y + 2/(2:ℝ)^r ≤ B ∧ (2:ℝ)^y ≤ 2^r := by
    have hpow : (2:ℝ)^y ≤ 2^(m i^cap-1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Nat.cast_sub (one_le_pow₀ (by omega)), Nat.cast_one]
      nlinarith [sq_nonneg ((m i:ℝ)-2)]
    have hp : 1 ≤ m i^cap := one_le_pow₀ (by omega)
    have hr : 2 / (2:ℝ)^r ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact le_self_pow₀ (by norm_num) (by unfold r; positivity)
    have he : B = 2^(m i^cap-1)*(2:ℝ) := by
      unfold B
      rw [← pow_succ,Nat.sub_add_cancel hp]
    refine ⟨?_,hpow.trans (pow_le_pow_right₀ (by norm_num) ((Nat.sub_le _ _).trans hg))⟩
    rw [he]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m i^cap-1)]
  have hw := hle (scale * R^(β+γ+2)) (by
    unfold scale R
    linarith only [hs,hcap])
  refine ⟨hw.1,hw.2,?_⟩
  simp only [Real.rpow_zero,mul_one] at ha
  unfold scale precision
  linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (m i))]

def Entry77UnifiedMinor {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (L : Type) [Field L] [NumberField L] (k e L₀ w : ℕ) (δ α r : ℝ) (b : ℕ) (fieldBound : ℝ)
    (precision deg : ℕ) (receiving : Prop) : Prop :=
  ∀ target : Prop, (
    let scale := Q484.Scales.precision α precision deg / 2
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
     {F : Type} [Field F] [NumberField F]
    [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [Algebra Base F]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s) (hu : 40 ≤ ((auxU k precision):ℝ)) (hsU : ((m*s : ℕ):ℝ) ≤ (auxU k precision))
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    {X Ξ : Type} [Fintype X] [DecidableEq X]
    {Z : Type}
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (mass₀ local₀ prec₀ : ℝ)
    (D₀ : Ideal (𝓞 F)) (hD : D₀ ≠ ⊥)
    (hd₀ : ∀ w z i j, (P w z i j).totalDegree ≤ degree)
    (hc₀ : ∀ w z i j, gridIdealClear D₀ (P w z i j))
    (ha₀ : ∀ w (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (P w z i j) ≤ mass₀)
    (pt : ∀ v, MarkParam I₁ J₁ → receiveField F prime place v)
    (rawBound₀ : ∀ v z i j, ‖algebraMap F (receiveField F prime place v) (raw₀ z i j)‖ ≤ (2:ℝ)^local₀)
    (hp₀ : receiving → ∀ v z i j, localPair ((2:ℝ)^local₀) ((2:ℝ)^(-40*prec₀))
      (algebraMap F (receiveField F prime place v) (raw₀ z i j))
      (eval (pt v) (MvPolynomial.map (algebraMap F (receiveField F prime place v)) (P v z i j))))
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
    let bits := m*s
    let width := Fintype.card (sliceData H m N s)
    let family := planar.stations hs hu hsU
    let t := ⌊(precision:ℝ)*smoothR precision^r⌋₊
    ∀ (htbits : bits₀ ≤ t) (hj : Fintype.card J ≤ 2^(2*(auxU k precision)^2))
    (hop : opBound ≤ 2^t) (hbd : bound₀ ≤ 2^t) (hbj : B₁ ≤ 2^t)
    (hlg : large ≤ 2^t)
    (hgap' : gap ≤ (2:ℝ)^(-(scale*(smoothR precision)^δ) -
      (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+((k*(3*2^k):ℕ):ℝ)+((t:ℝ)+t)*((k*(3*2^k):ℕ):ℝ))))
    (hnum :
    bits ≤ (auxU k precision) ∧ width ≤ 2^(auxU k precision) ∧ log width / log 2 ≤ (auxU k precision) ∧
     0 ≤ family.scale ∧ family.scale ≤ 3 ∧
    Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2) ∧
    (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1) ≤ precision^L₀ ∧ Fintype.card (MarkParam I₁ J₁) ≤ w )
    (hW₀ : W ≤ (precision:ℝ)*smoothR precision^r)
    (hlocal : localM ≤ (precision:ℝ)*smoothR precision^r)
    (hlog₀ : logCost ≤ (precision:ℝ)*smoothR precision^r)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ k : ℕ) : ℝ) ^ b)
    (hexp : k*b+1 ≤ e)
    (hDcost : normalizedLogNorm D₀ ≤ ((precision:ℝ)*smoothR precision^r) * Real.log 2)
    , target) → target

theorem entry77UnifiedMinor {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (L : Type) [Field L] [NumberField L] (k e L₀ w bound : ℕ) (β γ δ α r : ℝ)
    (hα : 0 < α) (hγ : 0 < γ) (b : ℕ) (fieldBound : ℝ)
    {seq deg : ℕ → ℕ} (paper : PaperScale seq deg) (hk : 2 ≤ k) (hb : 2 ≤ bound) :
    ∀ᶠ a in atTop, ∀ receiving : Prop,
      Entry77UnifiedMinor prime place L k e L₀ w δ α r b fieldBound (seq a) (deg a) receiving →
      Entry77UnifiedData prime place k e L₀ w bound β γ δ α r b fieldBound (seq a) (deg a) receiving := by
  filter_upwards [paper.box_base L hγ, entry77MinorScale paper (k:=k) (by omega) hb hα β γ]
    with a hminor scaleBounds
  intro receiving src target cont
  obtain ⟨hw,hw',hle⟩ := scaleBounds
  apply src
  intro scale s N x F _ _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ Copies _ _ ρ Γ planar hs hu hsU hwidth pack
  intro X Ξ _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt rawBound₀ hp₀ hm₀ slack expand hl raw hR polyL d₀ mass localM
  intro m₂ W logCost M T bits₀ rank encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
  intro opBound bits width family t htbits hj hop hbd hbj hlg hgap' hnum
  intro hW₀ hlocal hlog₀ hfield hexp hDcost
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hnum
  exact cont (F:=F) (L:=L) (H:=H) (m:=m) (I₁:=I₁) (J₁:=J₁) (I:=I) (J:=J) (Copies:=Copies)
    imag himag hw hw' planar hs hu hsU hwidth pack
    P raw₀ degree mass₀ local₀ prec₀ D₀ hD hd₀ hc₀ ha₀ pt rawBound₀ hp₀ hm₀ slack expand hl raw hR
    (m₂:=m₂) W logCost encode r₁ bound₀ B₁ b₁ gap large digitsOf fiber hlarge hgap hb₁ hmem hrep hcost hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal hE he arch cost hraw harch hlog hbound
    htbits hj hop hbd hbj hlg hgap' ⟨h₁,h₂,h₃,h₄,h₅,h₆,hle,h₇,h₈⟩
    hW₀ hlocal hlog₀ hminor hfield hexp hDcost

#print axioms entry77UnifiedMinor
end Q484.Katz
