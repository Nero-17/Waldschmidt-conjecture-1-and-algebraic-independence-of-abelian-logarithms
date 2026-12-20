import Q484.QuantFull.ReceivingPolyTower
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Geometry Q484.Division Q484.Scales Q484.Readout Q484.ReceivingFull
open Q484.Smooth Q484.Spread Q484.Main NumberField
open scoped NumberField
def polyArithmetic {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n dim N : ℕ} [NeZero N]
    {T ρ : Type} [Fintype T] [DecidableEq T] [Fintype ρ]
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (bix : Fin dim ≃ Fin n ⊕ T)
    (p : ℕ) [Fact p.Prime] (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (m c w : ℕ) (Hrec : ℝ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F) : Prop :=
    let R := smoothR m
    ∃ (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
      (ok : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
      (sample : Finset (FullGrid (Fin n ⊕ T) N))
      (B₀ G₁ : ℝ) (H₁ : FinitePlace F → ℝ),
    (∀ v, (label v).1 = pureLabel (fun i => v (.inl i))) ∧
    sample.Nonempty ∧ sample.card = ⌈R^31⌉₊^2 ∧
    0 ≤ B₀ ∧ B₀ ≤ R^w  ∧ 0 ≤ G₁ ∧ G₁ ≤ R^w ∧
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, trueVectorTuple bix C label 0 y i = z) B₀) ∧
    (∀ (v : InfinitePlace F) (b : Bool) z, arch (b,v) z →
      rowHeight C 0 pureLabel z v.embedding ≤ Real.exp B₀) ∧
    (∀ v, 0 ≤ H₁ v) ∧ (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (H₁ v)) ∧
    (∀ (v : FinitePlace F) (s : Bool) z, ok (s,v) z →
      ∀ (keep : chartKeep C 0 pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (H₁ v)) ∧
    (∀ s, coefficientCost s H₁ (fun _ => 0) ≤ G₁) ∧
    let bad := fun v : FinitePlace F => markedBad (T := T) (fun t => ok (t,v))
    let bad' := fun v : InfinitePlace F => markedBad (T := T) (fun t => arch (t,v))
    (∀ v x, (sample.filter fun y => x+y ∈ bad v).card ≤ c) ∧
    (∀ v x, (sample.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
    ∀ (w : ↥(receivingPlaces F v₀)) s y, ok (s,w.val) y → ∀ (keep : chartKeep C 0 pureLabel y) j t,
      ‖algebraMap F (receiveField F p v₀ ((receivingIndex F v₀).symm w))
        (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel y j).toMul.left (keep j))‖ ≤ Hrec

end Q484.QuantTheta
