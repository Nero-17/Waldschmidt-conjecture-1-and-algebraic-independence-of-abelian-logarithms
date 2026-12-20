import Q484.SignedFull.LocalPhysical
import Q484.SignedFull.ActualPhaseDirection
import Q484.HeightFull.ReceiveSignedSite
import Q484.SignedFull.LocalReindexed
import Q484.SignedFull.SingleRankFee
namespace Q484.CompareFull
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)


variable {A : Type}

open Q484.Crystal
theorem LocalModel.localizedOfChart [Fintype A] [DecidableEq A] [NumberField F] {Vars : Type} [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    (p : A₀ ≃ A)
    (op : R₀ → BoundedFrequency d m → Matrix A A (MvPolynomial Vars F))
    {I₀ J₁ : Type} (row col : J₁ → I₀) (scale : ℕ) (u₀ : Vars → Option (MarkIndex I₀ J₁))
    {L : ℕ} (i : MarkParam I₀ J₁ → Fin L)
    (w : (Fin k → Fin d) → MvPolynomial (MarkParam I₀ J₁) F)
    (hw : ∀ v, MvPolynomial.eval (fun j => gridNode F (i j)) (w v) = h₀ v)
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ
      (fun r u => ((op r u).map (MvPolynomial.eval (fun j => (signedSite row col scale u₀ i j : F)))).submatrix p p))
    {c deleted : ℕ} (hR : 0 < smoothR m) (hc : 1+6*(c:ℝ) ≤ smoothR m)
    (T U : Matrix A A F) (perm : Equiv.Perm A)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A:ℝ)*(2*(c:ℝ)))
    (hu : ((1-U).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A:ℝ)*(2*(c:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card A)
    (lift : R₀ → BoundedFrequency d m → Matrix A A F)
    (hl : ∀ r u, (lift r u).rank ≤ deleted + (1-U).rank + (1-waveShear perm T).rank)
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
    let new := fun r u => op r u * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift r u).map MvPolynomial.C
    let chart := fun r u => (new r u).map (chartSubstitution row col scale u₀)
    LocalizedLetters D E target power (K+1) C S g direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) (fun r u => (chart r u).submatrix p p) w χ ζ q a).map
        (MvPolynomial.eval (fun j => gridNode F (i j))))
      H (d^k*full.card) (m^k) (gridS k m) := by
  intro P₁ full J H P I new chart
  let chartNew := fun r u => (new r u).map (chartSubstitution row col scale u₀)
  let y := fun j => (signedSite row col scale u₀ i j : F)
  refine LocalModel.localizedOfReindexed p (left := fun r u => (op r u).map (MvPolynomial.eval y))
    model chartNew w (fun j => gridNode F (i j)) hw (K₁ := 1) ?_ hk S hindex idx hq hχ
  intro r u
  have heq : (chartNew r u).map (MvPolynomial.eval (fun j => gridNode F (i j))) =
      (new r u).map (MvPolynomial.eval y) := by
    ext a b : 1
    exact signedSite_eval row col scale u₀ i ((new r u) a b)
  rw [heq]
  exact singleRankFee hR hc T U π ht hu hd (lift r u) (hl r u) (op r u) y τ
#print axioms LocalModel.localizedOfChart
end Q484.CompareFull
