import Q484.MixedFull.TrueTowerFiniteBranches
import Q484.MixedFull.TrueVectorFinite

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.ReceivingFull
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [Field K] [Algebra K F]
    {n N : ℕ} [NeZero N] {ρ T : Type} [Fintype ρ] [Fintype T] [DecidableEq T]
    {A : AbelianVariety K} {E : VectorExtension A} {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) (Q : vectorPoints E T F)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (accept : Bool → FullGrid (Fin n) N → Prop)
    {L : Type} [NormedField L] (embed : F →+* L) (H : ℝ)
    (ha : ∀ s y, accept s y → chartKeep C (if s then 0 else Q.1) pureLabel y)
    (hb : ∀ s y, accept s y → ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel y) j t,
      ‖embed (sectionValue C.U (C.coord t)
        (gridBlock (if s then 0 else Q.1) pureLabel y j).toMul.left (keep j))‖ ≤ H)

include hl ha hb in
theorem trueTowerMarkedBlock (x : FullGrid (Fin n ⊕ T) N) (hx : x ∉ markedBad accept)
    (a : Option (Fin n ⊕ T)) :
    ∃ h : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ j, ‖embed (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left h)‖ ≤ H := by
  let R := fun y : E.ambientPoints F => ∃ h : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
    ∀ j, ‖embed (sectionValue C.U (C.coord j) y.toMul.left h)‖ ≤ H
  have hrow (r : Option T) (j : Option (Fin n)) :
      R (gridBlock (if r.isSome then 0 else Q.1) pureLabel (mixedHeightProj r x) j) := by
    have hacc := trueTowerMarkedAccept accept accept (fun _ _ h => h) x hx r
    have hkeep := ha _ _ hacc
    exact ⟨hkeep j,hb _ _ hacc hkeep j⟩
  change R _
  cases a with
  | none => simpa [gridBlock,mixedHeightProj,hl] using hrow none none
  | some a =>
    cases a with
    | inl i => simpa [gridBlock,mixedHeightProj,hl] using hrow none (some i)
    | inr t => simpa [gridBlock,mixedHeightProj,hl] using hrow (some t) none

theorem trueTowerMarkedJoint {K₀ : Type} [Field K₀] [NumberField K₀] [NumberField F] [Algebra K₀ F]
    (place : Ideal (𝓞 K₀)) [place.IsMaximal]
    (ac : Bool → ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop)
    (w : ↥(receivingPlaces F place)) :
    markedBad (T := T) (fun s => jointGood place (ac s) (other s) w.val) =
      markedBad (fun s => ac s w) := by
  have h : (fun s => jointGood place (ac s) (other s) w.val) = (fun s => ac s w) := by
    funext s y
    exact propext (jointGood_accept place (ac s) (other s) w y)
  rw [h]

#print axioms trueTowerMarkedBlock
#print axioms trueTowerMarkedJoint
end Q484.Mixed
