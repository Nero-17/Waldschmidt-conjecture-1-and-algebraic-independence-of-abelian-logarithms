import Q484.HeightFull.ChosenJointModels
import Q484.SignedFull.SplitLocalPerturb
import Q484.SignedFull.SingleJointChart
namespace Q484.CompareFull.Split
open Q484.Signed
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]


open Q484.Height Q484.Crystal MvPolynomial Matrix
variable {r d m : ℕ} [NeZero (m^(2*r))]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin (2*r) × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)


theorem chosenPerturbedModels [NumberField F]  [Nonempty β]
    {D E heightLoss : ℝ} {target : Option ℝ} {power : ℕ} {K K₁ Cside C : ℝ}
    {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (σ : F →ₐ[ℚ] ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    {L : ℕ} (x : MarkParam I J → Fin L)
    {q : R₀ → G → Fin d → ZMod (m^(2*r))} {χ : R₀ → G → G →* Fˣ}
    {ζ : F}
    {Vars : Type} (scale : ℕ) (labels : Vars → Option (MarkIndex I J))
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ (MvPolynomial Vars F))
    (raw : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F)
    (hk : 0 < (2*r)) (S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod (m^(2*r)))) (hindex : S.index = m)
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → β)
    let Jsize := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card Jsize × (((P₁ → ZMod (m^(2*r))) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let P := allowedLabels β (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))

    let node := fun i => gridNode F (x i)
    let w := fun j : Fin (2*r) → Fin d => coefficients row col r f a F (e ∘ j)
    let M := ((markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ).submatrix e e)ᵀ
    let h₀ := fun j => eval node (w j)
    (∀ g, Four (relabelGroup g S) D heightLoss m
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j)))) →
    (∀ b u, ((((left b u).map (eval (fun j => (signedSite row col scale labels x j : F)))).map σ.toRingHom -
      (raw b u).map σ.toRingHom).rank : ℝ) ≤ K₁*((smoothR m)^30)⁻¹*Fintype.card A₀) →
    (∃ g, LocalModel D E target power K Cside C g
      (globalFullTransform (fun _ : Fin (2*r) => M) (fun j => σ (h₀ j))) σ.toRingHom q χ h₀ ζ
      raw) →
    let state := Subtype P × ((RetainedBox full m Jsize × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    ∃ g y, Four (relabelGroup g S) D heightLoss m y ∧
    LocalizedLetters D E target power (K+K₁) Cside C S g
      y σ.toRingHom state
      (fun z => (singleJointChart P full m Jsize (jetOrder m) left w χ ζ q row col scale labels z).map (eval node))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  intro P₁ full J₀ H P node w M h₀ four fee model state
  obtain ⟨g,hg⟩ := model
  refine ⟨g,_,four g,?_⟩
  have changed := hg.perturb (fun b u => (left b u).map (eval (fun j => (signedSite row col scale labels x j : F)))) fee
  refine changed.localizedOfEq hk S hindex idx hq hχ _ ?_
  intro z
  exact singleJointChart_eval P full m J₀ (jetOrder m) left w χ ζ q row col scale labels x z

#print axioms chosenPerturbedModels
end Q484.CompareFull.Split

