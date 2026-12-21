import JATowerSupport
namespace Q484.Local
open NumberField
open scoped NumberField Classical

theorem towerNumberFieldUnits {F : Type} [Field F] [NumberField F]
    (x : F) (hx : x ≠ 0) : Set.Finite {l : FinitePlace F | l x ≠ 1} :=
  FinitePlace.hasFiniteMulSupport hx

theorem towerDenominatorSupportActual {F G D : Type} [Field F] [NumberField F]
    [Fintype G] (I : G → Type) [∀ g, Fintype (I g)]
    (deleted : G → Finset D) (den : ∀ g, I g → D → F)
    (nz : ∀ g i, ∀ x ∈ deleted g, den g i x ≠ 0)
    (B : ℕ) (base : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (I g))
    (detect : ∀ g (l : FinitePlace F), l ∉ base g → ∀ i ∈ bad g l,
      ∃ x ∈ deleted g, l (den g i x) ≠ 1) :
    ∃ r : G → Finset (FinitePlace F), (∀ g, base g ⊆ r g) ∧
      (∀ g l, l ∉ r g → bad g l = ∅) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → ∀ i, ∀ x ∈ deleted g,
        l (den g i x) = 1) :=
  towerDenominatorSupport I deleted den nz B base bad detect towerNumberFieldUnits

theorem towerNonunitRowsSupport {F G D : Type} [Field F] [NumberField F]
    [Fintype G] (I : G → Type) [∀ g, Fintype (I g)]
    (deleted : G → Finset D) (den : ∀ g, I g → D → F)
    (nz : ∀ g i, ∀ x ∈ deleted g, den g i x ≠ 0)
    (B : ℕ) (base : G → Finset (FinitePlace F)) :
    ∃ r : G → Finset (FinitePlace F), (∀ g, base g ⊆ r g) ∧
      (∀ g (l : FinitePlace F), l ∉ r g →
        (Finset.univ.filter fun i : I g => ∃ x ∈ deleted g, l (den g i x) < 1) = ∅) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → ∀ i, ∀ x ∈ deleted g,
        l (den g i x) = 1) := by
  refine towerDenominatorSupportActual I deleted den nz B base
    (fun g l => Finset.univ.filter fun i => ∃ x ∈ deleted g, l (den g i x) < 1) ?_
  intro g l _ i hi
  obtain ⟨x, hx, h⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨x, hx, ne_of_lt h⟩

#print axioms towerNonunitRowsSupport
end Q484.Local
