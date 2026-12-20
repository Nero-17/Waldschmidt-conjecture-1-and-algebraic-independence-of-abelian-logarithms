import Q484.SignedFull.SingleMaskedDelete26
import Q484.SignedFull.SingleMaskedDirectModels23
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)




open Q484.Height Q484.Main Q484.Division
theorem singleMaskedCountModels26 [NumberField F] {Vars V Γ : Type} [Nonempty β]
    {D E loss : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    (τ : Γ → F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ) (ζ : F)
    (perm : V → Equiv.Perm A₀)
    (op : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (w : (Fin k → Fin d) → MvPolynomial Vars F)
    {c s₀ : ℕ} (hR : 8 ≤ smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix A₀ A₀ F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card A₀:ℝ)*(2*(s₀:ℝ)))
    (except : V → Finset G)
    (count : ∀ v, (except v).card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G) :
    let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card G / ⌊smoothR m⌋₊^40)
    let mask := fun v (_ : R₀ × BoundedFrequency d m) => (Finset.univ (α := JetIndex d (jetOrder m))) ×ˢ except v
    ∀
    (lift : V → R₀ × BoundedFrequency d m → Matrix A₀ A₀ F)
    (hl : ∀ v a, ((lift v a).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card A₀:ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r))
    (source : ∀ v : V, ∀ γ : Γ, ∀ {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : Vars → Fin grid,
      let y := fun i => gridNode F (node i)
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
        Four (relabelGroup g S) D loss m direction ∧
        LocalModel D E target power K Cside C g direction (τ γ) q χ
          (fun i => MvPolynomial.eval y (w i)) ζ (fun r u => (waveShear (perm v) (op r u)).map (MvPolynomial.eval y))),
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    ∀ (v : V) (γ : Γ) {grid : ℕ}, 1 ≤ grid → grid ≤ m^5 → ∀ node : Vars → Fin grid,
    let y := fun i => gridNode F (node i)
    let new := fun r u => eraseRows (mask v (r,u)) (waveShear (perm v) (op r u)) *
      (waveShear (perm v) T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift v (r,u)).map MvPolynomial.C
    ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ) (direction : (Fin k → Fin d) → ℂ),
      Four (relabelGroup g S) D loss m direction ∧
      LocalizedLetters D E target power (K+1) Cside C S g direction (τ γ) I
        (fun a => (modelReplacement P full m J (jetOrder m)
          new w χ ζ q a).map (MvPolynomial.eval y))
        H (d^k*full.card) (m^k) (gridS k m) := by
  intro deleted mask lift hl hk S hindex idx hq hχ source
  obtain ⟨hd,hbad⟩ := singleMaskedDelete26 (JetIndex d (jetOrder m)) hR except count
  exact singleMaskedDirectModels23 (c:=c) (s₀:=s₀) (deleted:=deleted)
    τ q χ ζ perm op w (by linarith only [hR]) hc T ht hd mask (fun v _ => hbad v)
    lift hl hk S hindex idx hq hχ source

#print axioms singleMaskedCountModels26
end Q484.CompareFull.Split
