import Q484.MixedFull.TrueTowerMarkedBlock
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

local notation "Y" => FullGrid (Fin n ⊕ T) N

include hl ha hb in
theorem trueTowerExceptSubset (except : Finset Y)
    (regular : ∀ x : Y, (∀ a : Option (Fin n ⊕ T),
      ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ j, ‖embed (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H) →
      x ∉ except) :
    except ⊆ markedBad accept := by
  intro x hx
  by_contra hn
  exact regular x (trueTowerMarkedBlock C Q label pureLabel hl accept embed H ha hb x hn) hx

include hl ha hb in
theorem trueTowerExceptSample (except : Finset Y)
    (regular : ∀ x : Y, (∀ a : Option (Fin n ⊕ T),
      ∃ hx : (gridBlock Q label x a).1.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
      ∀ j, ‖embed (sectionValue C.U (C.coord j) (gridBlock Q label x a).1.toMul.left hx)‖ ≤ H) →
      x ∉ except)
    (sample : Finset Y) {count : ℕ}
    (hs : ∀ x : Y, (sample.filter fun y => x+y ∈ markedBad accept).card ≤ count) :
    except ⊆ markedBad accept ∧
      ∀ x : Y, (sample.filter fun y => x+y ∈ except).card ≤ count := by
  have sub := trueTowerExceptSubset C Q label pureLabel hl accept embed H ha hb except regular
  refine ⟨sub,fun x => (Finset.card_le_card ?_).trans (hs x)⟩
  intro y hy
  obtain ⟨hmem,he⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hmem,sub he⟩

#print axioms trueTowerExceptSubset
#print axioms trueTowerExceptSample
end Q484.Mixed
