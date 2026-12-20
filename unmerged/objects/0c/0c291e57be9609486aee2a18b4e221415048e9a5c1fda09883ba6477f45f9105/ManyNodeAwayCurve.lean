import Q484.HeightFull.MarkedPhysicalCurveFinite
import Q484.HeightFull.MarkedUnitSlopeWindow
import Q484.HeightFull.MarkedDeletion
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.Height.MarkedUnit
open Q484.Local Q484.AddChange WeierstrassCurve.Affine NumberField
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {L I : Type} [Field L] [NumberField L] [Fintype I] {J : I → Type}
    [∀ i, Fintype (Labels J i)]
local notation "Lab" => Labels J
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "VoidLab" => (fun _ : Fin 2 => Empty)

theorem manyNodeAwayCurve (a₂ a₃ g₂ g₃ : L) (u t : ∀ i, Lab i → L) :
    ∃ M₀ M₁ : ℕ, 0 < M₀ ∧ 0 < M₁ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (r : FinitePlace F → ℝ) (R : ℝ), (∀ v, 0 ≤ r v) →
      (∀ s, coefficientCost s r (fun _ => 0) ≤ R) →
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ 4*(Real.log M₀ + R)+4*(Real.log M₁ + R)) ∧
    ∀ {A₀ A₁ : Type} [AddCommGroup A₀] [AddCommGroup A₁]
      (φ₀ : A₀ →+ Point ((markedShort a₂ a₃).baseChange F))
      (φ : A₁ →+ Point ((markedShort g₂ g₃).baseChange F)),
    Function.Injective φ₀ → Function.Injective φ →
    ∀ (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁),
    (∀ i j, (2:ℕ) • φ (mark i j) ≠ 0) →
    (∀ i j, markedX (φ (mark i j)) = algebraMap L F (u (.inl i) j)) →
    (∀ i j, markedY (φ (mark i j)) = algebraMap L F (t (.inl i) j)) →
    ∀ (v : FinitePlace F) (m N : ℕ) (base : I → A₁) (a : Fin 2 → A₀) (b : Fin 2 → A₁)
      (B : Idx → F) (c : ∀ i, Lab i → F),
    (∀ i, base i ≠ 0 ∧ v (markedX (φ (base i))) ≤ Real.exp (r v)) →
    (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base i + w ≠ 0 ∧
      v (markedX (φ (base i + w))) ≤ Real.exp (r v)) →
    (∀ j, b j ≠ 0 ∧ v (markedX (φ (b j))) ≤ Real.exp (r v)) →
    (∀ j, a j ≠ 0 ∧ v (markedX (φ₀ (a j))) ≤ Real.exp (r v)) →
    (∀ z, markedCurveOutputs (gridPhysical (J:=Lab) (markedShort g₂ g₃) m N
      (fun i => φ (combined base (fun _ => b) i)) (fun i j => φ (marks mark i j)) B c) z →
      v z ≤ Real.exp (g v)) ∧
    (∀ z, markedCurveOutputs (gridPhysical (J:=VoidLab) (markedShort a₂ a₃) m N
      (fun i => φ₀ (a i)) (fun _ j => Empty.elim j) (fun i => B (.inr (false,i)))
      (fun _ j => Empty.elim j)) z → v z ≤ Real.exp (g v)) := by
  obtain ⟨M₀,h₀,f₀⟩ := markedPhysicalCurveFinite (K:=VoidLab) a₂ a₃
    (fun _ j => Empty.elim j) (fun _ j => Empty.elim j)
  obtain ⟨M₁,h₁,f₁⟩ := markedPhysicalCurveFinite g₂ g₃ u t
  refine ⟨M₀,M₁,h₀,h₁,?_⟩
  intro F _ _ _ r R hr cost
  obtain ⟨g₀,p₀,c₀,b₀⟩ := f₀ F r R hr cost
  obtain ⟨g₁,p₁,c₁,b₁⟩ := f₁ F r R hr cost
  refine ⟨fun v => g₀ v + g₁ v,fun v => add_nonneg (p₀ v) (p₁ v),?_,?_⟩
  · intro s
    simpa [coefficientCost,Finset.sum_add_distrib,add_div] using add_le_add (c₀ s) (c₁ s)
  intro A₀ A₁ _ _ φ₀ φ i₀ i₁ mark aux hm hu ht v m N base a b B c h win mov fix
  have plus (i : I) (j : J i) := win i j (mark i j) (by simp [slopeWindow])
  have minus (i : I) (j : J i) := win i j (-mark i j) (by simp [slopeWindow])
  have nz (x : A₁) (hx : x ≠ 0) : φ x ≠ 0 := fun he => hx (i₁ (he.trans (map_zero φ).symm))
  constructor
  · intro z hz
    refine (b₁ v m N _ _ B c ?_ ?_ ?_ ?_ ?_ ?_ ?_ z hz).trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (p₀ v)))
    · rintro (i|⟨s,j⟩)
      · refine ⟨nz _ (h i).1,fun j => ⟨?_,?_⟩⟩
        · intro he
          exact (minus i j).1 (by change φ (base i) = φ (mark i j) at he; rw [i₁ he,add_neg_cancel])
        · intro he
          change φ (base i) = -φ (mark i j) at he
          rw [← map_neg] at he
          exact (plus i j).1 (by rw [i₁ he,neg_add_cancel])
      · exact ⟨nz _ (mov j).1,fun k => Empty.elim k⟩
    · rintro (i|i) j
      · exact hm i j
      · exact Empty.elim j
    · rintro (i|i) j
      · exact hu i j
      · exact Empty.elim j
    · rintro (i|i) j
      · exact ht i j
      · exact Empty.elim j
    · rintro (i|⟨s,j⟩)
      · exact (h i).2
      · exact (mov j).2
    · rintro (i|i) j
      · rw [← map_add]; exact (plus i j).2
      · exact Empty.elim j
    · rintro (i|i) j
      · rw [← map_sub,sub_eq_add_neg]; exact (minus i j).2
      · exact Empty.elim j
  · intro z hz
    refine (b₀ v m N _ _ _ _ ?_ (fun _ j => Empty.elim j) (fun _ j => Empty.elim j)
      (fun _ j => Empty.elim j) (fun i => (fix i).2) (fun _ j => Empty.elim j)
      (fun _ j => Empty.elim j) z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (p₁ v)))
    intro i
    exact ⟨fun he => (fix i).1 (i₀ (he.trans (map_zero φ₀).symm)),fun j => Empty.elim j⟩
#print axioms manyNodeAwayCurve
end Q484.JointCrystal
