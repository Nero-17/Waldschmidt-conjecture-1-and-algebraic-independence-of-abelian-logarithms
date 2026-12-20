import Q484.SignedDirection.Entry75GuardRowsBigBound
import Q484.JointCrystal.ManyStreamPrincipal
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

open Q484.CompareFull
variable {Base F L : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] [Field L] [Algebra L F] [Algebra L ℂ]
    {k precision m H : ℕ} [NeZero (precision^k)]
    {I₁ J₁ X Z Rows Cols I J Copies : Type} [Fintype X] [DecidableEq X]
    [Fintype Rows] [DecidableEq Rows] [Fintype Cols] [DecidableEq Cols]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype Copies] [DecidableEq Copies]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    (P : ↥(primesOverFinset place (𝓞 F)) → Z → Matrix X X (MvPolynomial (MarkParam I₁ J₁) F))
    (raw₀ : Z → Matrix X X F) (degree : ℕ) (W : ℝ)
    (r₁ : ℕ) (B₁ b₁ gap : ℝ)
    (emb : F →ₐ[ℚ] ℂ)
    (rowEquiv : X ≃ Fin H × Rows) (f : (Fin m → Fin (precision^k)) ↪ Cols)
    (A : Matrix Rows Cols ℂ) (D : Matrix Cols Rows ℂ)
local notation "bits" => (m * gridS k precision)
local notation "Alphabet" => ((Fin bits × Bool) × RawDigit k)
local notation "size" => ((auxU k precision)^100*((bits+2)*(k*(3*2^k)*(k*degree)))+1)
local notation "tol" => (1 / (2:ℝ)^(gridP (auxU k precision) ⌊W⌋₊ + auxU k precision + 2))
local notation "places" => (primesOverFinset place (𝓞 F))

def GuardBigDigits (I J Copies : Type) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype Copies] [DecidableEq Copies] : Prop :=
    ∃ expand : Alphabet → List Z, (∀ a, (expand a).length ≤ k) ∧
    ∃ raw : Alphabet → Matrix X X F, (∀ a, raw a = ((expand a).map raw₀).prod) ∧
    let polyL := fun w a => ((expand a).map (P w)).prod
    ∃ digitsOf : Fin bits × Bool → ℤ → List Alphabet,
    (∀ v ∈ places, ∀ (node : MarkParam I₁ J₁ → Fin size) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := precision) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom Prod.mk J Copies I (auxU k precision) r₁ (gridY precision)
        ((2:ℝ)^(precision^10)) B₁ b₁ gap) ∧
    (∀ t z, ∀ q ∈ digitsOf t z, ∃ l, boundedLetter precision l ∧ (t,l) = q) ∧
    (∀ t z, |z| ≤ (2 : ℤ)^(waveBit t) * ⌊(gridY precision)^3/2⌋₊ →
      ∃ d : Fin k → ℤ, digitsOf t z = (digitLetters precision d).map (Prod.mk t)) ∧
    ∃ principal : Fin bits × Bool → ℤ → Matrix X X ℂ,
    (∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊(gridY precision)^3/2⌋₊ →
      ((distinguishedLift rowEquiv (fullWaveTerm f A D t shift) - principal t shift).rank : ℝ) ≤
        (Fintype.card X:ℝ) / smoothR precision^10) ∧
    (∀ t shift, |shift| ≤ (2 : ℤ)^(waveBit t) * ⌊(gridY precision)^3/2⌋₊ →
      ∀ i j, ‖principal t shift i j - emb (((digitsOf t shift).map raw).prod i j)‖ ≤ tol)

theorem guardBigDigitsOfStream
    (single : Z → Matrix X X F) (hZ : ∀ a, raw₀ a = single a)
    (expand : Alphabet → List Z) (raw : Alphabet → Matrix X X F)
    (stream : ManyStreamDigitResult (m:=precision) (s:=gridS k precision) (k:=k)
      (gridY precision) tol emb rowEquiv f A D raw single expand)
    (fiber : let polyL := fun w a => ((expand a).map (P w)).prod
      ∀ v ∈ places, ∀ (node : MarkParam I₁ J₁ → Fin size) (φ : F →ₐ[L] ℂ),
      OrbitFiber (m₂ := precision) (fun l => (streamLetters places polyL v l).map (eval (fun i => ((node i).val : F))))
        φ.toRingHom Prod.mk J Copies I (auxU k precision) r₁ (gridY precision)
        ((2:ℝ)^((precision:ℝ)^(10:ℝ))) B₁ b₁ gap) :
    GuardBigDigits (L:=L) (k:=k) (precision:=precision) place P raw₀ degree W r₁ B₁ b₁ gap
      emb rowEquiv f A D I J Copies := by
  obtain ⟨hl,hR,digits,principal,hE,he,_,hm,hr⟩ := stream
  have eq : (2:ℝ)^((precision:ℝ)^(10:ℝ)) = (2:ℝ)^(precision^10) := by
    rw [show (10:ℝ) = ↑(10:ℕ) by norm_num, Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast]
  rw [eq] at fiber
  rw [funext hZ]
  exact ⟨expand,hl,raw,hR,digits,fiber,hm,hr,principal,hE,he⟩

#print axioms guardBigDigitsOfStream
end Q484.SingleCrystal

