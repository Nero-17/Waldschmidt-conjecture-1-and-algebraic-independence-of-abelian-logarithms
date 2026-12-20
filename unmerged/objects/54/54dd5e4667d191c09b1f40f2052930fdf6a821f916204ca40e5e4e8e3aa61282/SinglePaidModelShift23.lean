import Q484.SignedFull.SingleFourierModel23
import Q484.SignedFull.SingleRootMatrix25
import Q484.HeightFull.ChosenGridFee
import Q484.SignedFull.SplitLocalPhysical
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F : Type} [Field F]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)




theorem LocalModel.localizedOfPaidShift23 [NumberField F] {Vars : Type} [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {χ : G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    (shift : Equiv.Perm G) (D₁ : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (hs : ∀ y, (shift y).toAdd = D₁.val.mulVec y.toAdd)
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F)) (y : Vars → F)
    (model : LocalModel D E target power K Cside C g direction τ divisionQ (fun _ => χ) h₀ ζ
      (fun r u => (op r u).map (MvPolynomial.eval y)))
    (w : (Fin k → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    {c s₀ deleted : ℕ} (hR : 0 < smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix A₀ A₀ F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card A₀)
    (mask : R₀ → BoundedFrequency d m → Finset A₀)
    (hbad : ∀ r u, (mask r u).card ≤ deleted)
    (lift : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hl : ∀ r u, ((lift r u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card A₀:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hχ : Function.Injective χ) :
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    let new := fun r u => eraseRows (mask r u) (waveShear perm (op r u)) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift r u).map MvPolynomial.C
    LocalizedLetters D E target power (K+1) Cside C S (g*D₁) direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ a).map (MvPolynomial.eval y))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro perm P₁ full J H P I new
  have moved := model.fourierShift23 shift (singleRootDual25 D₁) (g*D₁)
    (fun _ => singleRootMatrix25 ζ χ hv D₁ shift hs)
    (fun κ => singleRootFrequency25 κ g D₁)
  refine LocalModel.localizedOfCorrected moved new w y hw (K₁ := 1) ?_ hk S hindex idx
    (fun r => divisionQ_bijective r) (fun _ => hχ)
  intro r u
  exact chosenGridFeeEval hR T (lift r u) perm (mask r u) (hbad r u) ht (hl r u) hd hc
    (waveShear perm (op r u)) y τ

#print axioms LocalModel.localizedOfPaidShift23
end Q484.CompareFull.Split
