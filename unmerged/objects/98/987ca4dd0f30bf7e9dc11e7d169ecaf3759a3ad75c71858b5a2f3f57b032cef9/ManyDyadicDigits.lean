import Q484.JointCrystal.ManyStreamPrincipal
import Q484.SingleCrystal.ManyDyadicCommon
open Q484.General Q484.Compression
open Q484.JointCrystal NumberField
open Q484.HeightGrid Q484.Upper Q484.ExtensionsFull Q484.MovingCompare
namespace Q484.JointCrystal
open Q484.SingleCrystal Q484.CrystalFull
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
variable {Base : Type} [Field Base] [NumberField Base]
    (prime : ℕ) [Fact prime.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (k e L₀ w bound : ℕ) (β γ δ c : ℝ)

open Q484.Stopping Q484.Corners Q484.PositiveSection
def ManyDyadicDigits (k L₀ w : ℕ) (α r : ℝ) (b : ℕ) (fieldBound : ℝ) (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (C power : ℝ)
    (precision degreeAt : ℕ) (receiving : Prop) : Prop :=
    let scale := Q484.Scales.precision α precision degreeAt / 2
    ∀ target : Prop, (
    let s := gridS k precision
    let N := precision^k
    let x := gridY precision
    ∀
     {F : Type} [Field F] [NumberField F]
    [Algebra L F] [FiniteDimensional L F]
    [Algebra Base F]
    {H m : ℕ} {I₁ J₁ : Type} [Fintype I₁] [Fintype J₁] [DecidableEq I₁] [DecidableEq J₁]
    [Fintype (Col I₁ J₁)] [DecidableEq (Col I₁ J₁)]
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (imag : L) (himag : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]

    {Copies : Type} [Fintype Copies] [DecidableEq Copies] {ρ : ℕ} {Γ : Type}
    (planar : PlanarInput Γ) (hs : 0 < m*s)
    (hwidth : 0 < Fintype.card (sliceData H m N s))
    (pack : Packing (m*s) (Fintype.card (sliceData H m N s)) (auxU k precision) (Fintype.card Copies) (Fintype.card I) (Fintype.card J) ρ)
    {X : Type} [Fintype X] [DecidableEq X]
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
    (expand : (Fin (m*s) × Bool) × RawDigit k → List Z)
    (raw : (Fin (m*s) × Bool) × RawDigit k → Matrix X X F),
    let polyL := fun w a => ((expand a).map (P w)).prod
    let d₀ := k*degree
    let mass := (max 1 mass₀)^k

    let localM := local₀*(k+1)
    ∀     (W logCost : ℝ),
    let M := gridM (auxU k precision) ⌊W⌋₊
    let T := gridT (auxU k precision) ⌈logCost⌉₊
    let bits₀ := gridBits (auxU k precision) ⌊W⌋₊ ⌈logCost⌉₊
    let rank := coordinateRank H m N s x ((Fintype.card X:ℝ) / smoothR precision^10)
    ∀

    (r₁ : ℕ) (bound₀ B₁ b₁ gap : ℝ)
    (fiber : ∀ v ∈ (primesOverFinset place (𝓞 F)), ∀ (node : MarkParam I₁ J₁ → Fin (((auxU k precision)^100:ℕ)*((m*s+2)*(k*(3*2^k)*d₀))+1)) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := precision) (fun l => (streamLetters (primesOverFinset place (𝓞 F)) polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom (fun t l => (t,l)) J Copies I (auxU k precision) r₁ x bound₀ B₁ b₁ gap)
    (hgap : 0 ≤ gap)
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
    (principal : ManyStreamDigitResult (m:=precision) (s:=s) (k:=k) x
      (1 / (2:ℝ)^(gridP (auxU k precision) ⌊W⌋₊ + auxU k precision + 2))
      emb rowEquiv f A D raw raw₀ expand)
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
    let B := Q484.Scales.precision α precision degreeAt * smoothR precision^C
    let tol := (2:ℝ)^(-3*Q484.Scales.precision α precision degreeAt*smoothR precision^power)
    ∀ (hbd : bound₀ ≤ (2:ℝ)^(precision^10))
    (hbj : B₁ ≤ (2:ℝ)^B) (hbb : b₁ ≤ (2:ℝ)^B) (hgap' : gap ≤ tol+tol)
    (hmass : mass₀ ≤ (2:ℝ)^B) (hdegree : (degree:ℝ) ≤ B)
    (hj : Fintype.card J ≤ 2^(2*(auxU k precision)^2))
    (hwidthU : width ≤ 2^(auxU k precision)) (hwlog : log width / log 2 ≤ (auxU k precision))
    (hrows : Fintype.card (Fin (Fintype.card Copies) × (I × J)) + Fintype.card (Fin ρ) ≤ 2^(2*(auxU k precision)^2))
    (hmark : Fintype.card (MarkParam I₁ J₁) ≤ w)
    (hW₀ : W ≤ (precision:ℝ)*smoothR precision^C)
    (hlocal : localM ≤ (precision:ℝ)*smoothR precision^r)
    (hlog₀ : logCost ≤ (precision:ℝ)*smoothR precision^C)
    (fw : Q484.Local.complexBallApproximation F)
    (hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ fieldBound * ((precision ^ k : ℕ) : ℝ) ^ b)
    (hDcost : denCost ≤ (Q484.Scales.precision α precision degreeAt*smoothR precision^r) * Real.log 2),
    target) → target

theorem manyDyadicDigits {k L₀ w : ℕ} {α r : ℝ} {b : ℕ} {fieldBound : ℝ}
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {C power : ℝ}
    {m₀ Δ : ℕ} {receiving : Prop}
    (data : ManyDyadicDigits prime place k L₀ w α r b fieldBound L C power m₀ Δ receiving) :
    ManyDyadicCommon prime place k L₀ w α r b fieldBound L C power m₀ Δ receiving := by
  intro scale target run
  apply data target
  intro s N x F _ _ _ _ _ H m I₁ J₁ _ _ _ _ _ _ I J _ _ _ _ imag himag _ Copies _ _ ρ Γ planar hs hwidth pack
  intro X _ _ Z P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet hm₀ slack expand raw polyL d₀ mass localM
  intro W logCost M T bits₀ rank r₁ bound₀ B₁ b₁ gap fiber hgap hcost hb₀ hB₁ hρ _ Rows Cols _ _ _ _ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn principal arch cost hraw harch hlog hbound
  intro opBound dim bits width B tol hbd hbj hbb hgap' hmass hdegree hj hwidthU hwlog hrows hmark hW₀ hlocal hlog₀ fw hfield hDcost
  obtain ⟨hl,hR,digits,E,hE,he,_,hmem,hrep⟩ := principal
  exact run (F:=F) (I₁:=I₁) (J₁:=J₁) (Copies:=Copies) (I:=I) (J:=J) (ρ:=ρ)
    (H:=H) (m:=m) imag himag planar hs hwidth pack P raw₀ degree mass₀ local₀ prec₀ D₀ pt denCost jet
    hm₀ slack expand hl raw hR (m₂:=m₀) W logCost (fun t l => (t,l)) r₁ bound₀ B₁ b₁ gap digits fiber
    hgap hmem hrep hcost hb₀ hB₁ hρ emb rowEquiv f A D hda hA hdA hW hH hmp hdim hn E hE he
    arch cost hraw harch hlog hbound hbd hbj hbb hgap' hmass hdegree hj hwidthU hwlog hrows hmark
    hW₀ hlocal hlog₀ fw hfield hDcost
#print axioms manyDyadicDigits
end Q484.JointCrystal
