import Q484.MixedFull.TrueTowerFiniteBudget
import Q484.MixedFull.MarkedSynchronousSample
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division IsDedekindDomain
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem trueTowerFiniteBranches {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra K F] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {n N : ℕ} [NeZero N] {ρ : Type} [Fintype ρ]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (accept : Bool → ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (H : Bool → ℝ) (B : ℝ)
    (ha : ∀ s w y, accept s w y → chartKeep C (if s then 0 else Q) label y)
    (ho : ∀ s : Bool, ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ r, coefficientCost r f (fun _ => 0) ≤ H s) ∧
      ∀ v ∉ receivingPlaces F place, ∀ y, other s v y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (f v))
    (hr : ∀ (w : ↥(receivingPlaces F place)) (s : Bool) y, accept s w y →
      ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j))‖ ≤ B) :
    let ok := fun sv : Bool × FinitePlace F => jointGood place (accept sv.1)
      (fun v y => other sv.1 v y ∧ chartKeep C (if sv.1 then 0 else Q) label y) sv.2
    (∀ s v y, ok (s,v) y → chartKeep C (if s then 0 else Q) label y) ∧
    (∀ s (w : ↥(receivingPlaces F place)) y, ok (s,w.val) y ↔ accept s w y) ∧
    (∀ s v, v ∉ receivingPlaces F place → ∀ y, ok (s,v) y ↔
      other s v y ∧ chartKeep C (if s then 0 else Q) label y) ∧
    ∃ H₁ : FinitePlace F → ℝ, (∀ v, 0 ≤ H₁ v) ∧
      (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
      (∀ (v : FinitePlace F) (s : Bool) y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (H₁ v)) ∧
      (∀ r, coefficientCost r H₁ (fun _ => 0) ≤ H false + H true + Real.log N + Real.log (max 1 B)) := by
  intro ok
  have recOK (s) (w : ↥(receivingPlaces F place)) y : ok (s,w.val) y ↔ accept s w y :=
    jointGood_accept place (accept s) (fun v y => other s v y ∧
      chartKeep C (if s then 0 else Q) label y) w y
  have outOK (s) (v) (hv : v ∉ receivingPlaces F place) y : ok (s,v) y ↔
      other s v y ∧ chartKeep C (if s then 0 else Q) label y := by
    simp only [ok,jointGood_other place _ _ v hv]
  refine ⟨?_,recOK,outOK,?_⟩
  · intro s v y hy
    by_cases h : v ∈ receivingPlaces F place
    · exact ha s ⟨v,h⟩ y ((recOK s ⟨v,h⟩ y).mp hy)
    · exact ((outOK s v h y).mp hy).2
  refine trueTowerFiniteBudget p place C Q label ok H _ (Real.log_nonneg (le_max_left _ _)) ?_ ?_
  · intro s
    obtain ⟨f,hf,hc,hv⟩ := ho s
    exact ⟨f,hf,hc,fun v h y hy => hv v h y ((outOK s v h y).mp hy).1⟩
  · intro w s y hy keep j t
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hr w s y ((recOK s w y).mp hy) keep j t).trans (le_max_right _ _)

theorem trueTowerMarkedAccept {n N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    (ok accept : Bool → FullGrid (Fin n) N → Prop) (ha : ∀ s y, ok s y → accept s y)
    (y : FullGrid (Fin n ⊕ T) N) (hy : y ∉ markedBad ok) :
    ∀ a : Option T, accept a.isSome (mixedHeightProj a y) := by
  intro a
  apply ha
  by_contra h
  exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,h⟩)

#print axioms trueTowerFiniteBranches
#print axioms trueTowerMarkedAccept
end Q484.Mixed
