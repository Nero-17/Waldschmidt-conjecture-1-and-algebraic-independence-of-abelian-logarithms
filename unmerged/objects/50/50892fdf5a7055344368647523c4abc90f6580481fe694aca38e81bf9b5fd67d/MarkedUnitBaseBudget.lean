import Q484.HeightFull.MarkedUnitPairBudget
import Q484.HeightFull.MarkedUnitBaseFields
import Q484.HeightFull.MarkedUnitMapWindow

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Real
open scoped Classical
set_option maxHeartbeats 1500000
variable {F G U : Type} [Field F] [CharZero F] [AddCommGroup G] [AddCommGroup U] {g₂ g₃ : F}

def MarkedLocalEstimate
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
    (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (a : Fin 4 → (markedShort g₂ g₃).Point) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point)
    (Dset : Set (markedShort g₂ g₃).Point) : Prop :=
    ∀ (K : Type) [NormedField K] (τ : F →+* K) (D L C : ℝ),
      0 ≤ D → 0 ≤ L → (C = log (600^3*1200) ∨ IsUltrametricDist K ∧ C = 0) →
      ‖τ (g₂/4)‖ ≤ exp D → ‖τ g₃‖ ≤ exp D → ‖(τ (markedY q))⁻¹‖ ≤ exp D →
      (∀ z ∈ Dset, ‖τ (markedX z)‖ ≤ exp D) →
      (∀ w ∈ slopeWindow q t, w ≠ 0 → ‖τ (markedX w)‖ ≤ exp D) →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ D) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      (∀ i, |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
        (translatedSection_proj p W hW) (a i) Y₀)| ≤ D) →
      p Y ≠ 0 → p Y ≠ q → p Y ≠ -q →
      (∀ w ∈ slopeWindow q t, p Y+w ≠ 0 → ‖τ (markedX (p Y+w))‖ ≤ exp (D+L)) →
      |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤ 66*D + 7*L + 9*C

theorem markedBaseBudget (q A : U) (hA : addOrderOf A = 0) :
    ∃ (t : Fin 3 → U) (a : Fin 4 → U) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → U)
      (D : Set U), Function.Injective t ∧ (∀ i, t i ≠ 0) ∧ (∀ i, t i ≠ q) ∧
      D.Finite ∧ 0 ∉ D ∧ ∀ (F G : Type) [Field F] [CharZero F] [AddCommGroup G]
      (g₂ g₃ : F) (ι : U →+ (markedShort g₂ g₃).Point), Function.Injective ι →
      ∀ (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ)
        (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x),
      (∀ {K : Type} [NormedField K] (τ : F →+* K) (D R H : ℝ), 0 ≤ D →
        ‖(τ (markedY (ι q)))⁻¹‖ ≤ exp D →
        (R = 100*exp D ∧ H = log (600^3*1200) + 7*D) ∨
        (IsUltrametricDist K ∧ R = exp D ∧ H = 7*D) →
        pairFactorBound p κ W hW τ (fun z => τ (markedX z)) (ι q) (ι ∘ t) R H) →
      MarkedLocalEstimate p κ W hW (ι q) (ι ∘ t) (ι ∘ a)
        (fun i j k l => ι (d i j k l)) (ι '' D) := by
  obtain ⟨t,ht,h₀,hq⟩ := choose_three_shifts q A hA
  obtain ⟨a,d,D,hf,hn,works⟩ := markedBaseFields ↑(slopeWindow q t)
    (Finset.finite_toSet _) (slopeWindow_neg q t) A hA
  refine ⟨t,a,d,D,ht,h₀,hq,hf,hn,?_⟩
  intro F G _ _ _ g₂ g₃ ι hi p κ W hW law
  have h := works F G g₂ g₃ ι hi p κ W hW
  rw [image_slopeWindow] at h
  exact markedPairBudgetCore p κ W hW (ι q) (ι ∘ t) law (ι ∘ a)
    (fun i j k l => ι (d i j k l)) (ι '' D) h

#print axioms markedBaseBudget
end Q484.HeightFull
