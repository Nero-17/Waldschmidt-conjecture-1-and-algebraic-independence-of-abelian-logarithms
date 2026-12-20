import Q484.SingleCrystal.StreamVariableReceive
import Q484.JointCrystal.JetSample
import Q484.HeightFull.ChosenJointPair
import Q484.SingleCrystal.StreamPureJointPrice
import Q484.HeightFull.PureJetRightReceive
namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.General Q484.PositiveSection
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem jinPureZeroOne {ι κ K : Type} [Field K] {r d : ℕ} (e : Fin d ≃ Q484.Crystal.Col ι κ)
    (v : Fin r → Fin d) :
    pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) v = 0 ∨
    pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) v = 1 := by
  let f := Q484.JointCrystal.jetDirection ι κ K ∘ e
  have hd (j : Fin d) : f j = 0 ∨ f j = 1 := by
    unfold f
    rw [Function.comp_apply]
    change Q484.JointCrystal.jetDirection ι κ K (e j) = 0 ∨ Q484.JointCrystal.jetDirection ι κ K (e j) = 1
    cases e j <;> simp only [Q484.JointCrystal.jetDirection,Matrix.one_apply] <;> (try split_ifs) <;> simp
  by_cases h : ∃ i, f (v i) = 0
  · obtain ⟨i,hi⟩ := h
    exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  · exact .inr (Finset.prod_eq_one fun i _ => (hd _).resolve_left fun hi => h ⟨i,hi⟩)

theorem jinPureJetRightReceive {k d N : ℕ} [NeZero N] {β G K ι κ C : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] 
    [NormedField C] [IsUltrametricDist C] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] C]
    (embed : K →+* C) (e : Fin d ≃ Q484.Crystal.Col ι κ)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)))
    (L J₀ : ℕ) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ)
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1) :
    let h₀ := fun j : Fin k → Fin d => pureCoordinates k (Q484.JointCrystal.jetDirection ι κ K ∘ e) j
    ∀ t a b, ‖embed (jetRight χ q full L J₀ (movingDirection β h₀) ζ P m t a b)‖ ≤
      ((Fintype.card (Fin k × β → G) * (L + full.card * (m-1)).factorial : ℕ) : ℝ) := by
  intro h₀
  have hh (j) : h₀ j = 0 ∨ h₀ j = 1 := jinPureZeroOne (K:=K) e j
  have hv := movingDirectionEntry β h₀ (fun x => x = 0 ∨ x = 1) (.inl rfl) (.inr rfl) hh
  have hc := (jetDen (c₀:=1) (b:=1) χ q full L J₀ (movingDirection β h₀) ζ P m hχ hroot
    (by intro i j; rcases hv i j with h|h <;> simp [h])
    (by intro ψ i j; rcases hv i j with h|h <;> simp [h]) zero_le_one).1
  intro t a b
  apply naturalClearReceive p embed (by positivity)
  simpa only [one_pow,mul_one] using hc t a b
#print axioms jinPureJetRightReceive
end Q484.CompareFull

namespace Q484.CompareFull
open Q484.Tensor Q484.Readout
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {r d N : ℕ} [NeZero N] {β G K I J : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin (r)) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin (r)) (β × Fin d))ᶜ) ⊕ (Fin (r) → β))) (m J₁ J₀ : ℕ)
    (left : (Fin (r) × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial (MarkParam I J) K))
    (χ : (Fin (r) × β) → G → G →* Kˣ) (ζ : K) (q : (Fin (r) × β) → G → Fin d → ZMod N)



theorem entry75JinReceive [Finite I] [Fintype J] [DecidableEq J]

    {ι κ : Type} (e : Fin d ≃ Q484.Crystal.Col ι κ)
    (left₀ : (Fin (r) × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {F : Type} [NormedField F] [CharZero F] [IsUltrametricDist F]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (σ : K →+* F) {E : Type} [Field E] [CharZero E] (incl : E →+* F) (z : MarkParam I J → E)

    (dataW : StreamDirectionData I J K r d)
    (receiving : Prop) (hW : receiving → ∀ i, eval (incl ∘ z) (MvPolynomial.map σ (dataW.coeff i)) =
      σ (pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) i))
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hraw : ∀ s u i j, ‖σ (left₀ s u i j)‖ ≤ B)
    (hleft : receiving → ∀ s u i j, localPair B ε (σ (left₀ s u i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (left s u i j))))
    (hχ : ∀ s, Function.Injective (χ s)) (hroot : ζ ^ N = 1)
    (hden : ((Fintype.card (Fin (r) × β → G) * (J₁ + full.card * (m-1)).factorial : ℕ) : ℝ) ≤ B)
    (l : SingleAlphabet (Fin (r) × β) d m)
    (i j : Subtype P × ((RetainedBox full m J₁ × (Fin (r) × β → G)) × (Fin (r) × β → JetIndex d J₀))) :
    ‖σ (singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates r (Q484.JointCrystal.jetDirection ι κ K ∘ e) v)) ζ P m) l i j)‖ ≤ B ∧
    (receiving → localPair B ε (σ (singleLetters (RetainedBox full m J₁) (Subtype P) left₀
      (jetRight χ q full J₁ J₀ (movingDirection β
        (fun v => pureCoordinates (r) (Q484.JointCrystal.jetDirection ι κ K ∘ e) v)) ζ P m) l i j))
      (eval (incl ∘ z) (MvPolynomial.map σ (modelReplacement P full m J₁ J₀ left
        dataW.coeff χ ζ q l i j)))) :=
  by
  constructor
  · cases l with
    | inl t =>
      simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, Matrix.of_apply]
      split_ifs
      · exact hraw _ _ _ _
      all_goals simp [hB]
    | inr t => exact (jinPureJetRightReceive p σ e χ q full J₁ J₀ ζ P m hχ hroot t i j).trans hden
  intro hr
  exact singlePair P full m J₁ J₀ left
    dataW.coeff χ ζ q left₀
    (fun v => pureCoordinates (r) (Q484.JointCrystal.jetDirection ι κ K ∘ e) v)
    σ (incl ∘ z) hB hε (hleft hr)
    (hW hr)
    (fun t a b => (jinPureJetRightReceive p σ e χ q full J₁ J₀ ζ P m hχ hroot t a b).trans hden) l i j

#print axioms entry75JinReceive
end
end Q484.CompareFull







