import JZTowerRank
namespace Q484.Local
open NumberField
open scoped NumberField Classical

theorem towerDenominatorSupport {F G D : Type} [Field F] [NumberField F]
    [Fintype G] (I : G → Type) [∀ g, Fintype (I g)]
    (deleted : G → Finset D) (den : ∀ g, I g → D → F)
    (nz : ∀ g i, ∀ x ∈ deleted g, den g i x ≠ 0)
    (B : ℕ) (base : G → Finset (FinitePlace F))
    (bad : ∀ g, FinitePlace F → Finset (I g))
    (detect : ∀ g (l : FinitePlace F), l ∉ base g → ∀ i ∈ bad g l,
      ∃ x ∈ deleted g, l (den g i x) ≠ 1)
    (finiteUnits : ∀ x : F, x ≠ 0 → Set.Finite {l : FinitePlace F | l x ≠ 1}) :
    ∃ r : G → Finset (FinitePlace F), (∀ g, base g ⊆ r g) ∧
      (∀ g l, l ∉ r g → bad g l = ∅) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → l ((2 : F)^B) = 1) ∧
      (∀ g (l : FinitePlace F), l ∉ r g → ∀ i, ∀ x ∈ deleted g,
        l (den g i x) = 1) := by
  let values : Finset F := insert ((2 : F)^B)
    (Finset.univ.biUnion fun g => Finset.univ.biUnion fun i =>
      (deleted g).image (den g i))
  have nonzero : ∀ z ∈ values, z ≠ 0 := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]
      exact pow_ne_zero _ (by norm_num)
    obtain ⟨g, _, hg⟩ := Finset.mem_biUnion.mp h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact nz g i x hx
  have finite : Set.Finite (⋃ z ∈ (↑values : Set F), {l : FinitePlace F | l z ≠ 1}) :=
    values.finite_toSet.biUnion fun z hz => finiteUnits z (nonzero z hz)
  let r := fun g => base g ∪ finite.toFinset
  have unitOutside (g : G) (l : FinitePlace F) (hl : l ∉ r g) (z : F)
      (hz : z ∈ values) : l z = 1 := by
    by_contra hn
    exact hl (Finset.mem_union.mpr (.inr (finite.mem_toFinset.mpr
      (Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hn⟩⟩))))
  have denOutside : ∀ g (l : FinitePlace F), l ∉ r g → ∀ i, ∀ x ∈ deleted g,
      l (den g i x) = 1 := by
    intro g l hl i x hx
    exact unitOutside g l hl _ (Finset.mem_insert.mpr (.inr
      (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩⟩)))
  refine ⟨r, fun _ _ h => Finset.mem_union.mpr (.inl h), ?_,
    fun g l hl => unitOutside g l hl _ (Finset.mem_insert_self _ _), denOutside⟩
  intro g l hl
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨x, hx, hn⟩ := detect g l (fun h => hl (Finset.mem_union.mpr (.inl h))) i hi
  exact hn (denOutside g l hl i x hx)

end Q484.Local
