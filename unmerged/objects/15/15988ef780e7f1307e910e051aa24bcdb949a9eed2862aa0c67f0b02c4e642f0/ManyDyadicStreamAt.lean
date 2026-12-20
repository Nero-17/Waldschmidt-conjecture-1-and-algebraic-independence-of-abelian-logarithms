import Q484.SingleCrystal.ManyDyadicStreamData
import Q484.JointCrystal.ManyDyadicWindow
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
    (α r : ℝ) (b : ℕ) (fieldBound : ℝ)
    {ι E : Type} [Fintype ι] [DecidableEq ι] [Field E] [CharZero E]
    (m : ℕ) (A : Frame ℂ) (B : ι → Frame E)
    (f : MvPolynomial (Empty ⊕ Slots ι) ℚ)
    {D : ℕ} (a : ManyNode ι D)
    (sub : Submodule ℂ (Words ι m → ℂ)) (form : (Words ι m → ℂ) →L[ℂ] ℂ)

def ManyDyadicStreamAt (precision degreeAt : ℕ) : Prop :=
  sub ⊓ LinearMap.ker form.toLinearMap < sub →
    ∀ y : ManyNode ι D → Words ι m → ℂ, (∀ i, y i ∈ sub) → (∀ i, form (y i) = 0) →
      (∀ i, ‖manyPhysicalJet m A (manyGridValue f) a i - y i‖ ≤ ((2:ℝ)^(precision^4))⁻¹) →
      ManyDyadicStreamData prime place k e L₀ w bound β γ δ c α r b fieldBound precision degreeAt
        (manyReceivingJet m B a (aeval (manyEntries Empty.elim B) f) (manyGridValueOver E f a) =
          pureCoordinates (2*m) (manyDirection ι E))

theorem manyDyadicStreamAt_endpoint {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (hα : 0 < α) (hr : 0 ≤ r) (hβ : r+1 < β) (hk : 2 ≤ k) (hb : 11 ≤ bound) :
    ∀ᶠ n in atTop, ∀ {D : ℕ} (a : ManyNode ι D) (sub : Submodule ℂ (Words ι m → ℂ))
      (form : (Words ι m → ℂ) →L[ℂ] ℂ),
      ManyDyadicStreamAt prime place k e L₀ w bound β γ δ c α r b fieldBound m A B f a sub form (seq n) (deg n) →
      ManyDyadicAt prime place k e e L₀ w bound β γ δ c (upperQ α (seq n) (deg n)) (seq n)
        sub form (manyPhysicalJet m A (manyGridValue f) a)
        (manyReceivingJet m B a (aeval (manyEntries Empty.elim B) f) (manyGridValueOver E f a) =
          pureCoordinates (2*m) (manyDirection ι E)) := by
  filter_upwards [dyadicStreamConditionalUnifiedJet prime place k e L₀ w bound β γ δ c α r hα hr hβ b fieldBound paper hk hb] with n endpoint
  intro D a sub form src strict y mem zero approx
  exact src strict y mem zero approx _ (endpoint _)

#print axioms manyDyadicStreamAt_endpoint
end Q484.JointCrystal

