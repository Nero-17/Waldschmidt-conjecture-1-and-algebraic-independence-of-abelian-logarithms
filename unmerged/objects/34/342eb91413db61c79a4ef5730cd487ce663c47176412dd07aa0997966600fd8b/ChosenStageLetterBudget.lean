import Q484.HeightFull.ChosenMeasuredBudget
import Q484.HeightFull.ChosenStageJoint
import Q484.HeightFull.ChosenMeasuredArchRight
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
theorem chosenStageLetterBudget [Nonempty (MarkParam I J)] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) 
    {seq δ : ℕ → ℕ} (scale : PaperScale seq δ) (hk : 2 ≤ 2*r) (hd : 0 < d)
    (hc₀ : 0 < gridDenominator row col r f a)
    (eF p₀ : ℕ) (hp : 1 < p₀) (BF : ℝ) {A cA : ℝ} (ha : 43 ≤ A) (hA : A+1 ≤ cA) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈(X m)^3⌉₊
    let N := m^(2*r)
    let GG := Multiplicative (Fin d → ZMod N)
    let jj := jetOrder m
    let Y := JetIndex d jj × GG
    let R := smoothR m
    let P₀ := (m:ℝ)*(δ i:ℝ)^(2*exponent d (2*r))
    let L := P₀*R^(A-1)
    let J₁ := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → β)
    ∀ [NeZero N] [Nonempty β] {F : Type} [Field F] [NumberField F]
      (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {M precision₀ costU polyCost polyArch : ℝ} (hM : (m:ℝ)*R^25 ≤ M)
      (hML : M ≤ L) (hP : precision₀ ≤ L) (hc : costU + 2*polyCost ≤ L)
      {V : Type} {K : V → Type} [∀ v, NormedField (K v)]
      (σ : ∀ w, F →+* K w) {A₀ : Type} [Field A₀] [CharZero A₀]
      (incl : ∀ w, A₀ →+* K w) (z : MarkParam I J → A₀)
      (raw : BoundedFrequency d m → Matrix Y Y F) (U : Matrix Y Y F)
      (repl : V → BoundedFrequency d m → Matrix Y Y (MvPolynomial (MarkParam I J) F))
      (D₀ : ℕ) (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod N))
      (χ : GG → GG →* Fˣ) (ζ : F) (hf : aeval (projectMarks z) f = 0)
      (hroot : ζ^N = 1) (hχ : Function.Injective χ),
    let labels := allowedLabels β (S : Set ((Fin (2*r) → Fin d) → ZMod N))
    let phase : (Fin (2*r) × β) → GG → Fin d → ZMod N := divisionQ
    let ee := ⌈M / (Real.log p₀ / Real.log 2)⌉₊
    let level := 2 * ee + ⌈40 * precision₀ / (Real.log p₀ / Real.log 2)⌉₊ + 1
    let archT := (2:ℝ)^polyArch
    let costT := 2*polyCost
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (p₀:ℝ)^level / (p₀:ℝ)^ee)^2
    let costLift := 2 * (ee:ℝ) * Real.log p₀ + Real.log (max 1 archLift)
    (∃ E : Ideal (𝓞 F), ∀ {r N : ℕ} [NeZero N] {β : Type} [Fintype β] [DecidableEq β]
    (labels : (↥(allSelections (Fin (2*r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype labels)] [DecidableEq (Subtype labels)]
    (full : Finset (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β))) (J₁ : ℕ)
    (χ : (Fin (2*r) × β) → GG → GG →* Fˣ) (ζ : F) (phase : (Fin (2*r) × β) → GG → Fin d → ZMod N)
    (ix : Fin d ≃ Col I J) (f : MvPolynomial (MarkIndex I J) ℚ) (anchor : MarkIndex I J → ℤ)
    (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight χ phase full J₁ jj (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J F) (ix ∘ v))) ζ labels m) l)
    (hf : aeval (projectMarks z) f = 0)
    (hM : ((Fintype.card (Fin (2*r) × β → GG) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ (2:ℝ)^M)
    {small : ℝ}
    (hroot : ζ ^ N = 1)
    (hden : Real.log ((Fintype.card (Fin (2*r) × β → GG) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ small * Real.log 2) 
    (hχ : ∀ s, Function.Injective (χ s)),
    let cost := costU + (costT + costLift + Real.log 2)
    let B := (Fintype.card Y:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let T := J₁ + full.card * (m-1)
    let n := Fintype.card (Fin (2*r) × β → GG) * (gridDenominator row col r f anchor)^T * T.factorial
    let den := E * Ideal.span {(n : 𝓞 F)}
    let letters := fun w => modelReplacement labels full m J₁ jj (fun _ => repl w)
      (fun v => coefficients row col r f anchor F (ix ∘ v)) χ ζ phase
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f anchor)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f anchor ℚ w))
    let b := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f anchor)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + jj : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))
    den ≠ ⊥ ∧
    normalizedLogNorm den ≤ cost + (small * Real.log 2 + T * Real.log (gridDenominator row col r f anchor : ℝ)) ∧
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤
      Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) right)) ∧
    ∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*precision₀)) (σ w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (letters w l i j)))) →
    ∀ (Z : SingleAlphabet (Fin (2*r) × β) d m → Matrix (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) (Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))) F)
    (hZ : ∀ l, Z l = singleLetters (RetainedBox full m J₁) (Subtype labels) (fun _ u => raw u * U)
      (jetRight (fun _ => χ) phase full J₁ jj (movingDirection β
        (fun v => pureCoordinates (2*r) (direction I J F) (e ∘ v))) ζ labels m) l),
    let B := (Fintype.card Y:ℝ) * (((D₀:ℝ)+1)^Fintype.card (MarkParam I J) * (archT + archLift))
    let T := J₁ + full.card * (m-1)
    let letters := fun w => modelReplacement labels full m J₁ jj (fun _ => repl w)
      (fun v => coefficients row col r f a F (e ∘ v)) (fun _ => χ) ζ phase
    let deg := max D₀ ((J₁ + full.card*(m-1))*fixedDegree row col r f a)
    let C₀ := globalMass Finset.univ (fun w : Word I J r =>
      nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))
    let b := max 1 (C₀ * ((deg+1:ℕ):ℝ)^fixedDegree row col r f a)
    let right := (1 + Fintype.card ↥(allSelections (Fin (2*r)) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ) ⊕ (Fin (2*r) → β)) : ℝ) *
          b * (1 + jj : ℝ)^Fintype.card (Fin (2*r) × β)) ^ (J₁ + full.card * (m-1))
    let Y := Subtype labels × ((RetainedBox full m J₁ × (Fin (2*r) × β → GG)) × (Fin (2*r) × β → JetIndex d jj))
    let archM := P₀*R^cA
    (deg:ℝ) ≤ archM →
    Fintype.card Y * (gridMassFactor (MarkParam I J) deg * max (B * ((deg+1:ℕ):ℝ)^D₀) right) ≤ (2:ℝ)^archM →
    ∃ den : Ideal (𝓞 F),
    (∀ w l i j, (letters w l i j).totalDegree ≤ deg) ∧
    (∀ w l i j, gridIdealClear den (letters w l i j)) ∧ den ≠ ⊥ ∧
    (deg:ℝ) ≤ archM ∧
    (∀ w (τ : F →ₐ[ℚ] ℂ) l i, ∑ j, nodeMass τ 1 (letters w l i j) ≤ (2:ℝ)^archM) ∧
    (∀ w l i j, localPair ((2:ℝ)^M) ((2:ℝ)^(-40*precision₀)) (σ w (Z l i j))
      (eval (incl w ∘ z) (MvPolynomial.map (σ w) (letters w l i j)))) ∧
    normalizedLogNorm den / Real.log 2 ≤ archM := by
  filter_upwards [chosenMeasuredBudget scale hk hd hc₀ eF p₀ hp BF ha hA] with i budget
  intro m β N GG jj Y R P₀ L J₁ P₁ full nz nb F _ _ hfield M precision₀ costU polyCost polyArch hM hML hP hc
    V K _ σ A₀ _ _ incl z raw U repl D₀ S χ ζ hf hroot hχ labels phase ee level archT costT archLift costLift
    joint Z hZ B T letters deg C₀ b right state archM hdM hsize
  obtain ⟨h₁,h₂,_,cost⟩ := budget phase divisionQ_bijective F hfield hM hML hP hc
  obtain ⟨E,run⟩ := joint
  obtain ⟨hne,hden,hdeg,hclear,hmass,pair⟩ := run labels full J₁ (fun _ => χ) ζ phase e f a Z hZ hf h₁ hroot h₂ (fun _ => hχ)
  exact ⟨_,hdeg,hclear,hne,hdM,fun w τ l x => (hmass w τ l x).trans hsize,pair,cost hden⟩
#print axioms chosenStageLetterBudget
end Q484.CompareFull.Split
