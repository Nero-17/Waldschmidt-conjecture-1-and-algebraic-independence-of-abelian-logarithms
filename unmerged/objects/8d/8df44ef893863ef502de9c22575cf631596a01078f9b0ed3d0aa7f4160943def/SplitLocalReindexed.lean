import Q484.SignedFull.SplitLocalCorrected
import Q484.SignedFull.LocalCorrected
import Q484.CompareFull.LocalModelEval
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)


variable {A : Type}

theorem LocalModel.localizedOfReindexed [Fintype A] [DecidableEq A] [NumberField F] {Vars : Type} [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    (p : A₀ ≃ A)
    {left : R₀ → BoundedFrequency d m → Matrix A A F}
    (model : LocalModel D E target power K Cside C g direction τ q χ h₀ ζ (fun r u => (left r u).submatrix p p))
    (new : R₀ → BoundedFrequency d m → Matrix A A (MvPolynomial Vars F))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (y : Vars → F)
    (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    {K₁ : ℝ} (hfee : ∀ r u, ((((new r u).map (MvPolynomial.eval y)).map τ - (left r u).map τ).rank : ℝ) ≤
      K₁*((smoothR m)^30)⁻¹*Fintype.card A)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    LocalizedLetters D E target power (K+K₁) Cside C S g direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) (fun r u => (new r u).submatrix p p) w χ ζ q a).map (MvPolynomial.eval y))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro P₁ full J H P I
  refine model.localizedOfCorrected (fun r u => (new r u).submatrix p p) w y hw
    (K₁ := K₁) ?_ hk S hindex idx hq hχ
  intro r u
  change ((((((new r u).map (MvPolynomial.eval y)).map τ - (left r u).map τ).submatrix p p).rank : ℝ) ≤ _)
  rw [Matrix.rank_submatrix,Fintype.card_congr p]
  exact hfee r u

end Q484.CompareFull.Split

