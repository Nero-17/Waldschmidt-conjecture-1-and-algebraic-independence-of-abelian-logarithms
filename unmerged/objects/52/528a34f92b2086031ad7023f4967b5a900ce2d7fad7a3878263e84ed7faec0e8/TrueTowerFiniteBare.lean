import Q484.MixedFull.TrueTowerFiniteBudget
import Q484.MixedFull.MarkedSynchronousSample
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division IsDedekindDomain
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

theorem trueTowerFiniteBare {F K : Type} [Field F] [NumberField F] [Field K]
    [NumberField K] [Algebra K F] (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {n N : ℕ} [NeZero N] {ρ : Type} [Fintype ρ]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : E.ambientPoints F)
    (label : (Fin n → ZMod N) →+ E.ambientPoints F)
    (accept : Bool → ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (H : Bool → ℝ) (B : ℝ)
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
      (other sv.1) sv.2
    (∀ s (w : ↥(receivingPlaces F place)) y, ok (s,w.val) y ↔ accept s w y) ∧
    (∀ s v, v ∉ receivingPlaces F place → ∀ y, ok (s,v) y ↔
      other s v y) ∧
    ∃ H₁ : FinitePlace F → ℝ, (∀ v, 0 ≤ H₁ v) ∧
      (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
      (∀ (v : FinitePlace F) (s : Bool) y, ok (s,v) y →
        ∀ (keep : chartKeep C (if s then 0 else Q) label y) j t,
          v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q) label y j).toMul.left
            (keep j)) ≤ Real.exp (H₁ v)) ∧
      (∀ r, coefficientCost r H₁ (fun _ => 0) ≤ H false + H true + Real.log N + Real.log (max 1 B)) := by
  intro ok
  have recOK (s) (w : ↥(receivingPlaces F place)) y : ok (s,w.val) y ↔ accept s w y :=
    jointGood_accept place (accept s) (other s) w y
  have outOK (s) (v) (hv : v ∉ receivingPlaces F place) y : ok (s,v) y ↔
      other s v y := by
    simp only [ok,jointGood_other place _ _ v hv]
  refine ⟨recOK,outOK,?_⟩
  refine trueTowerFiniteBudget p place C Q label ok H _ (Real.log_nonneg (le_max_left _ _)) ?_ ?_
  · intro s
    obtain ⟨f,hf,hc,hv⟩ := ho s
    exact ⟨f,hf,hc,fun v h y hy => hv v h y ((outOK s v h y).mp hy)⟩
  · intro w s y hy keep j t
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact (hr w s y ((recOK s w y).mp hy) keep j t).trans (le_max_right _ _)

#print axioms trueTowerFiniteBare
end Q484.Mixed
